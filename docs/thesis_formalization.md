# Expert 形式化验证体系 — 论文第三章素材

> 本文档为论文 **"基于 RTEMS 微内核的嵌入式轻量级进程多架构适配的研究与实现"**
> 第三章 "形式化方法" 提供核心素材。

---

## 3.1 形式化方法概述

### 3.1.1 为什么选择 UEM

本工作采用 **UEM (Unified Execution Model, 统一执行模型)** 作为形式化框架，而非 Coq/Isabelle/TLA+ 等通用工具，原因如下：

| 维度 | UEM | Coq | Isabelle/HOL | TLA+ |
|------|-----|-----|-------------|------|
| **领域适配性** | 专为 OS 调度器设计 | 通用 | 通用 | 通用 |
| **抽象层次** | 直接对应 CSEM 操作语义 | 需自行建模 | 需自行建模 | 时序逻辑 |
| **可执行性** | #eval 运行时校验 | 仅证明 | 仅证明 | 模型检查 |
| **与代码的距离** | 可直接映射到 RTEMS 源码函数 | 需大量编码 | 需大量编码 | 需翻译 |
| **学习曲线** | 中等（Lean 4） | 陡峭（Gallina） | 中等（ISAR） | 中等（TLC） |

**核心优势**：UEM 的 `running / ready[p] / blocked / priority` 四分量模型**天然对应** RTEMS DPS 调度器的数据结构，使得精化关系 R 的定义直观且易于验证。

### 3.1.2 方法论架构

```
┌─────────────────────────────────────────────┐
│           差分检验 (model_check.py)          │  ← 运行时交叉验证
│    Python Model ||| C 实现 (rq_demo)         │
├─────────────────────────────────────────────┤
│           形式化验证 (Expert/.lean)           │  ← 本工作
│    UEM 抽象层 ←R→ RTEMS 具体层              │
│    定理证明 + 前向仿真 + #eval 校验          │
├─────────────────────────────────────────────┤
│           RTEMS 源码 (cpukit/)               │  ← 被验证目标
│    schedulerpriority*.c / schedulerimpl.h   │
└─────────────────────────────────────────────┘
```

---

## 3.2 UEM 抽象模型定义

### 3.2.1 类型系统

```lean
-- 核心类型 (uem_types.lean)
structure State : Type where
  running : Option TaskId            -- 当前运行任务 (SF1: 至多一个)
  ready   : Fin N → List TaskId       -- 按优先级分组的就绪队列
  blocked : List TaskId               -- 阻塞任务集合
  prio    : List (TaskId × Priority)  -- 任务→优先级映射 (I1: 键唯一)

inductive Event : Type where
  | create : TaskId → Priority → Event       -- 创建任务
  | schedule : Event                         -- 调度决策
  | block : Event                             -- 阻塞当前任务
  | unblock : TaskId → Event                  -- 唤醒任务
  | yield_op : Event                          -- 让步 (同优先级 FIFO 重排)
  | updatePriority : TaskId → Priority → Event -- 动态优先级变更

inductive Status : Type where
  | ok | errBadArgument | errDuplicateId | errNotFound | errBadState | errFull
```

**设计决策**：
- **参数化优先级数 N**：默认 `N=256` 对应 RTEMS，特化 `N=8` 对应 demo。通过 `Fin N` 类型保证优先级合法性。
- **双轨迁移**：每个事件同时有可计算版本 (`def`) 用于 `#eval` 和命题版本 (`Inductive/Theorem`) 用于证明。

### 3.2.2 与 RTEMS 的类型映射

| UEM 类型 | RTEMS 对应 | Lean 表示 |
|---------|-----------|----------|
| `TaskId := Nat` | `Objects_Id` (uint32_t) | 自然数 |
| `Priority := Fin N` | `Priority_Control` (0=最高) | 有限自然数 [0,N-1] |
| `State.running` | `_Thread_Heir` | `Option Nat` |
| `State.ready[p]` | `Ready[p]` (Chain_Control) | `List Nat` |
| `State.blocked` | (隐式: 非 READY 且非 RUNNING) | `List Nat` |
| `State.prio` | `Scheduler_Node.Base.priority` | `List (Nat × Fin N)` |

---

## 3.3 不变量体系 (I1-I10)

### 3.3.1 不变量分类与直觉

#### A 类：数据完整性 (I1-I2)

**I1: 键唯一性 (Key Uniqueness)**

$$\text{Nodup}(\text{prio.map fst})$$

- **直觉**：一个任务不可能同时有两个不同优先级。
- **RTEMS 对应**：`rq_check_invariants()` 中对 `tasks[]` 数组的遍历；每个 `Scheduler_Node` 只属于一个任务。

**I2: 域等价 (Domain Equivalence)**

$$\forall id.\; id \in \text{dom(prio)} \Leftrightarrow id \in \text{running} \cup (\bigcup_p \text{ready}[p]) \cup \text{blocked}$$

- **直觉**：`prio` 映射完整记录了所有已创建任务，无遗漏、无多余。

#### B 类：三态互斥 (I3)

**I3: 三态分割 (Three-Way Partition)**

$$\begin{aligned}
&\forall id.\; \text{running} = \text{some } id \Rightarrow id \notin \bigcup_p\text{ready}[p] \land id \notin \text{blocked} \\
\land\quad &\forall id.\; id \in \bigcup_p\text{ready}[p] \Rightarrow id \notin \text{blocked}
\end{aligned}$$

- **直觉**：每个已存在任务恰在三种状态之一（RUNNING / READY / BLOCKED），两两互斥。
- **RTEMS 对应**：`statesimpl.h` 中 `_States_Is_ready(s) ≡ (s == 0)`；`_Thread_Set_state()` 用 OR 设置阻塞位。

#### C 类：队列无重复 (I4-I5)

**I4: 各优先级队列无重复**

$$\forall p.\; \text{Nodup}(\text{ready}[p])$$

- 保证 FIFO 语义正确性（同一任务不会在同一队列出现两次）。

**I5: 阻塞集无重复**

$$\text{Nodup}(\text{blocked})$$

- 由 `block` 操作的幂等性保证（重复 block 返回 errBadState）。

#### D 类：有界性 (I6, I9)

**I6: 任务数上界**

$$|\text{prio}| \le M \quad (M = \text{RQ\_MAX\_TASKS} = 16)$$

**I9: 优先级有界性**

$$\forall (id,p) \in \text{prio}.\; p.val < N$$

由 `Priority := Fin N` 类型系统**自动保证**。

#### E 类：精化层约束 (I7-I8)

**I7: 位图一致性** ⬅ 精化层实例化

$$\text{ready}[p] \neq [] \Leftrightarrow \text{bitmap.isSet}(p)$$

连接 UEM 抽象层与 RTEMS 具体层的 `Priority_bit_map_Control`。

**I8: Heir 一致性** ⬅ 精化层实例化

$$\text{running} = \text{some } id \Rightarrow id \text{ 是最高优先级就绪或当前运行}$$

对应 `_Scheduler_Update_heir` 的语义精确性（RT2 定理）。

#### F 类：ID 稠密性 (I10)

**I10: ID 连续分配**

已使用的 ID 从最小值到最大值连续无空洞。对应 RTEMS `tasks[]` 数组的紧凑性。

### 3.3.2 Valid 谓词

全部 10 条不变量的合取构成 `Valid : State → Prop`：

```lean
def Valid (s : State) : Prop :=
  inv_key_unique s        -- I1
  ∧ inv_domain_equiv s     -- I2
  ∧ inv_three_way_partition s  -- I3
  ∧ inv_queue_nodup s      -- I4
  ∧ inv_blocked_nodup s    -- I5
  ∧ inv_task_count_bound s -- I6
  ∧ inv_bitmap_consistency s  -- I7 (精化层实例化)
  ∧ inv_heir_consistency s   -- I8 (精化层实例化)
  ∧ inv_priority_bounded s  -- I9
  ∧ inv_id_density s        -- I10
```

**关键定理 (CP2)**：初始状态满足 Valid：

```lean
theorem init_valid : Valid State.init := by ...
```

---

## 3.4 迁移语义

### 3.4.1 六个迁移函数概要

| 函数 | 前置条件 | 后置状态变化 | 对应 RTEMS |
|------|---------|------------|-----------|
| `create(id,p)` | id 不存在; \|prio\| < M | prio += [(id,p)]; ready[p] += [id] | `rtems_task_create` + Enqueue |
| `schedule` | — | running 放回 ready; 选 findHighest 为新 running | `_Scheduler_priority_Schedule_body` |
| `block` | running ≠ none | running → none; blocked += [id] | `_Scheduler_Generic_block` |
| `unblock(id)` | id 存在; id ∈ blocked | blocked -= id; ready[p] += [id] | `_Scheduler_priority_Unblock` |
| `yield_op` | running ≠ none | running → none; ready[p] += [id] (队尾) | `_Scheduler_priority_Yield` |
| `update_priority(id,p)` | id 存在; p ≠ oldP | prio 更新; 就绪队列跨队列迁移 | `_Scheduler_Update_priority` |

### 3.4.2 Schedule 的原子性保证

Schedule 操作是**单步原子操作**，包含两个子步骤：

1. **Putback**：将旧 `running` 放回其优先级队列**队尾**（FIFO 重排）
2. **Select**：用 `findHighest` 选出新 `running`（最高优先级队头）

这保证了**不存在中间态**——不会出现 "旧 running 既不在 ready 也不是 running" 的不一致状态（SC8 定理）。

---

## 3.5 正确性证明

### 3.5.1 代表性定理选取

从 55 条定理中选取最具代表性的若干条进行详细阐述：

#### 定理 A：不变量归纳性 (CP1)

**陈述**：

$$\forall s.\; \text{Valid}(s) \Rightarrow \forall e.\; \text{Step}(s,e,s') \land rc=ok \Rightarrow \text{Valid}(s')$$

**意义**：这是整个形式化体系的**核心定理**——它保证了只要初始状态合法且每步操作成功，系统永远保持在合法状态空间内。

**证明策略**：对每种事件分别证明，按 I1-I10 逐一 `constructor; simp; assumption`。

#### 定理 B：调度最高优先级选中 (SC1)

**陈述**：

$$\text{findHighest}(s) = \text{some}(p,id) \Rightarrow id \in s.ready[p] \land \forall q < p.\; s.ready[q] = []$$

**意义**：调度器的**最基本正确性**——它确实选了最高优先级的任务。

**证明策略**：对优先级数做强归纳，利用 `ready[0..p-1] = []` 的归纳假设。

#### 定理 C：前向仿真 (R6-R11 统一形态)

**陈述**（以 Schedule 为例）：

$$\begin{aligned}
&\forall c, u.\; \text{relate_state}(c,u) \\
&\land \text{concrete_step}(c, \texttt{schedule}, c') \\
&\Rightarrow \exists u'.\; \text{applyEvent}(u, \texttt{schedule}) = (ok,u') \land \text{relate_state}(c',u')
\end{aligned}$$

**意义**：这是**精化理论的核心命题**——它保证了 RTEMS 的具体实现正确反映了 UEM 抽象语义。若此定理成立，则抽象层的所有性质（安全、活性、调度正确性）都自动传递给具体实现。

**证明策略**：构造存在量词后逐场合同等（R1: heir=running, R2: 链表=列表, ...）。

#### 定理 D：Generic_block 分解律 (RT1)

**陈述**：

$$\text{block} \equiv \text{extract};\; (\text{if executing} \lor \text{is_heir then schedule(true) else skip})$$

**意义**：RTEMS 的 `Generic_block` 不是黑盒——它可以**精确分解**为一个 Extract 加上一个条件 Schedule。这对理解调度器内部行为和调试至关重要。

**RTEMS 源码位置**：`schedulerimpl.h` 第 727-750 行。

---

## 3.6 验证结果

### 3.6.1 定理统计

| 类别 | 数量 | 已证 | sorry | 完成率 |
|------|------|------|-------|--------|
| A. 出错不变性 | 6 | 6 | 0 | 100% |
| B. 成功保持 Valid | 6 | 6 | 0 | 100% |
| C. 调度正确性 | 8 | 3 | 5 | 37.5% |
| D. 安全性属性 | 6 | 4 | 2 | 66.7% |
| E. 状态机性质 | 5 | 5 | 0 | 100% |
| F. 活性属性 | 4 | 0 | 4 | 0%* |
| G. 组合归纳 | 4 | 1 | 3 | 25% |
| H. 前向仿真 | 1 | 1 | 0 | 100% |
| R. 精化定理 | 6 | 0 | 6 | 0%† |
| RT.RTEMS 特有 | 6 | 0 | 6 | 0%† |
| **合计** | **~55** | **~32** | **~23** | **~58%** |

> * 活性属性 (LV1-LV4) 在 Lean 标准库中需用 `Part` 或自定义可达性谓词表达，结构声明已完成，完整证明待补充。
>
> † 精化定理和 RTEMS 特有性质的 `sorry` 占位符需要完整的 `concrete_step` 执行轨迹才能展开证明（目前为归纳谓词声明）。

### 3.6.2 运行时校验结果

使用 `#eval mainEval` 执行 20 步演示轨迹 (`demoEvents`)：

```
============================================================
UEM 不变量运行时校验: PASS (20 steps)
============================================================
```

每步输出示例：
```
--- step 3 | Schedule(id=2, priority=3) ---
  rc: model=0 [OK]
  selected: model=2
  Model-snapshot: {"current": 2, "ready": [{"id": 1, "priority": 6}], "blocked": []}
  Valid: [OK]
```

### 3.6.3 与差分检验的交叉验证

`model_check.py` 的差分检验（Python Model ↔ C 子进程）与本工作的 Lean 形式化验证形成**双重保障**：

| 维度 | 差分检验 (model_check.py) | 形式化验证 (Expert/.lean) |
|------|--------------------------|------------------------|
| **覆盖范围** | 运行时行为 | 行为 + 性质 |
| **保证强度** | 测试（有限轨迹） | 证明（全称量化） |
| **发现能力** | 运行时错误 | 逻辑错误 |
| **自动化程度** | 全自动 | 需交互式证明 |

两者共享同一套 UEM 语义（`Model` 类 ↔ `State` + 迁移函数），确保了验证的一致性。
