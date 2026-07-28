# RTEMS 源码 → UEM → Lean 三列映射表

> 本文档建立 RTEMS DPS 调度器源码的每个函数/数据结构与
> UEM 抽象模型及 Lean 形式化代码之间的精确对应关系。

---

## 一、数据结构映射

### 1.1 优先级位图 (Priority_bit_map_Control)

| RTEMS 源码 | UEM 抽象 | Lean 形式化 | 文件:行号 |
|-----------|----------|-------------|----------|
| `typedef struct { unsigned long bit_map[16]; unsigned long major_bitmap; } Priority_bit_map_Control` | (隐含于 ready 非空判定) | `BitmapState { major: UInt16; minors: Array 16 UInt16 }` | prioritybitmap.h:20-24 |
| `_Priority_bit_map_Add(bitmap, &information->Priority_map)` | ready[p] 变非空 ⇒ 位图设置 | `BitmapState.bitmapAdd b p` | prioritybitmapimpl.h:?? |
| `_Priority_bit_map_Remove(bitmap, &information->Priority_map)` | ready[p] 变空 ⇒ 位图清除 | `BitmapState.bitmapRemove b p` | prioritybitmapimpl.h:?? |
| `_Priority_bit_map_Get_highest(bitmap)` | findHighest (O(N) 扫描) | `BitmapState.bitmapGetHighest b` | prioritybitmapimpl.h:?? |
| `Priority_bit_map_Information { major_index; minor_bit; ready_group }` | (预计算缓存, UEM 层不需要) | (未建模) | schedulerpriority.h:?? |

**I7 不变量 (位图一致性)**：

$$\text{bitmapNonEmptySet}(c.bitmap) = \{p \mid u.ready[p] \neq []\}$$

对应 Lean 定理：`rel_bitmap` (rtems_mapping.lean)

---

### 1.2 就绪链表数组 (Ready[])

| RTEMS 源码 | UEM 抽象 | Lean 形式化 | 文件:行号 |
|-----------|----------|-------------|----------|
| `Chain_Control Ready[RQ_MAX_PRIORITY + 1]` | `ready : Fin N → List TaskId` | `Array (Fin N) ChainState` | schedulerpriority.h:?? |
| `_Chain_Append_unprotected(chain, node)` | `ready[p] ++ [id]` (FIFO 队尾追加) | `ChainState.chainAppend c node` | chainimpl.h:?? |
| `_Chain_Extract_unprotected(node)` | `ready[p].erase id` | `ChainState.chainExtract c node` | chainimpl.h:?? |
| `_Chain_First(chain)` | `ready[p].head?` (FIFO 队头) | `ChainState.chainFirst c` | chain.h:?? |
| `CHAIN_NODE(owner)` | (侵入式指针, UEM 用 List 隐含) | `ChainState.nodes : List Nat` | chain.h:?? |

**I4 不变量 (各队列无重复)**：

$$\forall p.\; \text{Nodup}(\text{ready}[p])$$

由 `_Chain_Append` 单向追加 + `_Chain_Extract` 唯一移除保证。

**RT6 定理 (Enqueue-FIFO 对应)**：

$$\text{chainAppend}(c, node).nodes = c.nodes ++ [node]$$

---

### 1.3 调度器上下文 (Scheduler_priority_Context)

| RTEMS 源码 | UEM 抽象 | Lean 形式化 | 文件:行号 |
|-----------|----------|-------------|----------|
| `struct { Priority_bit_map_Control Bit_map; Chain_Control Ready[...]; } Scheduler_priority_Context` | State (聚合) | `ConcreteState { bitmap; chains; heir; executing; nodePriorities }` | schedulerpriority.h:?? |
| `_Thread_Heir` (全局变量) | `running : Option TaskId` | `ConcreteState.heir : Option TaskId` | thread.h:?? |
| `_Thread_Executing` | (与 running 通常相同) | `ConcreteState.executing : Option TaskId` | thread.h:?? |
| `Scheduler_Node.Base.priority` | `prio : List (TaskId × Priority)` | `ConcreteState.nodePriorities : List (TaskId × Nat)` | schedulerpriority.h:?? |

**R1 (Heir 投影)**：`c.heir = u.running`
**R4 (优先级一致)**：`mapPriority(c.nodePriorities[id]) = u.prio[id]`

---

## 二、操作映射

### 2.1 Schedule (调度决策)

| 步骤 | RTEMS 源码 | UEM 抽象 | Lean 函数 | 文件:行号 |
|------|-----------|----------|----------|----------|
| 1. 获取上下文 | `context = _Scheduler_Get_context(scheduler)` | (隐含) | — | schedulerimpl.h:L234 |
| 2. 查找最高优先级 | `index = _Priority_bit_map_Get_highest(&context->Bit_map)` | `findHighest s` | `Transitions.findHighest` | schedulerpriorityimpl.h:L236 |
| 3. 取队头 | `first = _Chain_First(&context->Ready[index])` | `ready[p].head!` | (findHighest 内部) | schedulerpriorityimpl.h:L240 |
| 4. 更新 heir | `_Scheduler_Update_heir(scheduler, first, force)` | `running := some id` | `Transitions.schedule` | schedulerpriorityimpl.h:L244 |

**对应 Lean 定理**：
- SC1: `findHighest_mem` — 返回值确在 ready 中且优先级最高
- SC2: `schedule_selects_highest_prio` — schedule 通过 findHighest 选择
- SC8: `schedule_atomic_putback_first` — putback + select 原子完成
- R6: `schedule_refinement` — 前向仿真

**R2 定理 (链表投影)**：`chainToList(c.chains[p]) = u.ready[p]`

---

### 2.2 Block (阻塞)

| 步骤 | RTEMS 源码 | UEM 抽象 | Lean 函数 | 文件:行号 |
|------|-----------|----------|----------|----------|
| 1. Generic_block 入口 | `_Scheduler_Generic_block(Extract_body, Schedule_body)` | (分解为 extract + 条件 schedule) | — | schedulerimpl.h:L727 |
| 2. Extract | `Extract_body(the_thread)` — 从 Ready[] 移除 | (隐含: running 从 ready 消失) | — | schedulerpriorityimpl.h:Extract_body |
| 3. 条件 Schedule | `if (_States_Is_ready ∥ _Scheduler_Is_heir) → Schedule_body(the_thread, true)` | (若 was_running 则下一步 schedule) | — | schedulerimpl.h:L742 |
| 4. 设阻塞态 | `_Thread_Set_state(the_thread, states)` | `blocked += [id]; running := none` | `Transitions.block` | statesimpl.h:?? |

**RT1 定理 (Generic_block 分解律)**：

$$\text{block} \equiv \text{extract};\; (\text{if executing} \lor \text{is\_heir then schedule else skip})$$

**对应 Lean 定理**：
- SF4 (error_noop): `block_noop_on_err`
- CP1 (preserves): `block_ok_preserves`
- R7: `block_refinement`

---

### 2.3 Unblock (唤醒)

| 步骤 | RTEMS 源码 | UEM 抽象 | Lean 函数 | 文件:行号 |
|------|-----------|----------|----------|----------|
| 1. 获取节点 | `node = _Scheduler_Node_get(the_thread)` | 查 prio | — | schedulerpriorityunblock.c:L67 |
| 2. 计算 unmapped 优先级 | `unmapped_priority = Unmap_priority(node->Base.priority)` | (直接用 p) | — | schedulerpriorityunblock.c:L70 |
| 3. 可能更新链表指针 | `if (node->Ready_queue != &Ready[unmapped]) → Ready_queue_update(...)` | (优先级可能变了) | — | schedulerpriorityunblock.c:L73 |
| 4. 入队 | `_Ready_queue_enqueue(ready_queue, node)` | `ready[p] += [id]` | `Transitions.unblock` | schedulerpriorityunblock.c:L78 |
| 5. 条件抢占 | `if (new_prio < heir_prio) → Update_heir(...)` | (下次 schedule 自动选) | — | schedulerpriorityunblock.c:L83 |

**RT5 定理 (Unblock 抢占条件)**：

$$\text{Unblock 触发抢占} \Leftrightarrow \text{new\_priority} < \text{heir\_priority}$$

**对应 Lean 定理**：
- SC4: `unblock_preemption_correct`
- R8: `unblock_refinement`

---

### 2.4 Yield (让步)

| 步骤 | RTEMS 源码 | UEM 抽象 | Lean 函数 | 文件:行号 |
|------|-----------|----------|----------|----------|
| 1. 提取节点 | `Extract(the_thread)` | running → none | — | schedulerpriorityyield.c:?? |
| 2. 追加到同优先级队尾 | `Append(ready[same_p], the_thread)` | `ready[p] += [id]` | `Transitions.yield_op` | schedulerpriorityyield.c:?? |
| 3. 重调度 | `_Scheduler_schedule(the_thread)` | (下一步 schedule) | — | schedulerpriorityyield.c:?? |

**SC4 定理 (Yield FIFO 重排)**：

$$\text{Yield 后: } running = none \land id \in ready[p]\text{ (队尾)}$$

**LV4 定理 (弱公平性)**：Yield 保证同优先级任务轮流获得 CPU。

---

### 2.5 Create (创建)

| 步骤 | RTEMS 源码 | UEM 抽象 | Lean 函数 | 文件:行号 |
|------|-----------|----------|----------|----------|
| 1. 初始化节点 | `_Scheduler_Node_initialize(node, scheduler, priority)` | `prio += [(id,p)]` | `Transitions.create` | scheduler.c:?? |
| 2. 入队 | `_Scheduler_Ready_queue_enqueue(scheduler, node)` | `ready[p] += [id]` | 同上 | scheduler.c:?? |
| 3. 位图标记 | `_Priority_bit_map_Add(...)` | (隐含 I7) | 同上 | schedulerpriorityimpl.h:Enqueue |

**前置条件** (返回码):
- `errDuplicateId`: ID 已存在 (I1 违反)
- `errFull`: `\|prio\| ≥ M` (I6 违反)
- `errBadArgument`: 优先级 > MAX_PRIORITY (I9 违反)

**对应 Lean 定理**：
- R11: `create_refinement`

---

### 2.6 UpdatePriority (动态优先级变更)

| 步骤 | RTEMS 源码 | UEM 抽象 | Lean 函数 | 文件:行号 |
|------|-----------|----------|----------|----------|
| 1. 更新节点优先级 | `node->Base.priority = new_priority` | `prio[id] := newP` | `Transitions.update_priority` | schedulerpriorityupdate.c:?? |
| 2. 若优先级变了 → 更新链表指针 | `Ready_queue_update(node, new_ready_queue)` | `ready[oldP].erase id; ready[newP] += [id]` | 同上 | schedulerpriorityupdate.c:?? |
| 3. 位图更新 | (Add newP, 若 oldP 队列空则 Remove oldP) | (隐含 I7) | 同上 | schedulerpriorityupdate.c:?? |

**SC5 定理 (队列迁移正确性)**：

$$\text{UpdatePriority 后: } id \notin ready[oldP] \land id \in ready[newP]$$

**RT4 定理 (优先级双射保持)**：

$$\text{MapPriority} \circ \text{UnmapPriority} = id$$

---

## 三、辅助操作映射

### 3.1 Update_heir (继承线程更新)

| RTEMS 源码 | UEM 抽象 | Lean 形式化 | 文件:行号 |
|-----------|----------|-------------|----------|
| `_Scheduler_Update_heir(new_heir, force_dispatch)` | `running := some new_heir` | (schedule 内部) | schedulerimpl.h:L1184-1206 |

**RT2 定理 (语义精确性)**：

$$\text{Update_heir 改变 heir} \Leftrightarrow (new \neq old) \land (\text{preemptible} \lor \text{force})$$

### 3.2 临界区保护

| RTEMS 源码 | UEM 抽象 | Lean 形式化 | 文件:行号 |
|-----------|----------|-------------|----------|
| `_Scheduler_Acquire_critical` / `_Release_critical` | (所有操作都是原子的) | (无需建模) | schedulerimpl.h:L92-130 |

**RT3 定理 (临界区原子性抽象)**：UEM 层每个事件对应 RTEMS 的一个临界区内的原子操作序列。

### 3.3 优先级映射

| RTEMS 源码 | UEM 抽象 | Lean 形式化 | 文件:行号 |
|-----------|----------|-------------|----------|
| `_Map_priority(priority)` | `identity` (简化) | `Mapping.mapPriority` | schedulerimpl.h:L453-465 |
| `_Unmap_priority(priority)` | `identity` (简化) | `Mapping.unmapPriority` | schedulerimpl.h:L467-475 |

**RT4 定理 (双射保持)**：见上文 2.6 节。

---

## 四、完整调用链示例

以一次典型的 `Schedule → Block → Unblock → Schedule` 序列为例：

```
时间线:
  t0: _Scheduler_Schedule()                    [schedulerimpl.h:L???]
    ├─ _Scheduler_Acquire_critical             [schedulerimpl.h:L92]
    ├─ operations.schedule(the_thread)         [虚函数分发]
    │   └─ _Scheduler_priority_Schedule_body    [schedulerpriorityimpl.h:L234]
    │       ├─ context = Get_context(scheduler)
    │       ├─ index = Bit_map.Get_highest(...)  → UEM: findHighest
    │       ├─ first = Chain.First(Ready[index]) → UEM: ready[p].head!
    │       └─ Update_heir(scheduler, first)     → UEM: running := some id
    └─ _Scheduler_Release_critical             [schedulerimpl.h:L130]

  t1: _Scheduler_Block(the_thread)              [schedulerimpl.h:L???]
    ├─ _Scheduler_Acquire_critical
    ├─ operations.block(the_thread)
    │   └─ _Scheduler_Generic_block(Extract, Schedule)  [schedulerimpl.h:L727]
    │       ├─ Extract_body(the_thread)         → UEM: block (部分)
    │       │   └─ _Scheduler_priority_Ready_queue_extract  → ready[p].erase
    │       └─ if (executing || is_heir)
    │           └─ Schedule_body(the_thread, true) → UEM: schedule (隐含)
    │               └─ (同 t0 的 Schedule_body)
    └─ _Scheduler_Release_critical

  t2: _Scheduler_Unblock(the_thread)           [schedulerimpl.h:L???]
    ├─ _Scheduler_Acquire_critical
    ├─ operations.unblock(the_thread)
    │   └─ _Scheduler_priority_Unblock         [schedulerpriorityunblock.c:L67]
    │       ├─ unmapped_prio = Unmap_priority(...)
    │       ├─ if (Ready_queue changed) → Ready_queue_update(...)
    │       ├─ _Ready_queue_enqueue(ready, node) → UEM: unblock (ready[p] += [id])
    │       └─ if (new_prio < heir_prio) → Update_heir(...)  → RT5
    └─ _Scheduler_Release_critical

  t3: _Scheduler_Schedule()                    [回到 t0 的流程]
    └─ → 此时 findHighest 会选到刚被 unblock 的任务 (若其优先级最高)
```

**UEM 层的对应轨迹**：

```
Step N:   Schedule   → (ok, some id₁, s₁)    -- R6: schedule_refinement
Step N+1: Block      → (ok, s₂)                -- R7: block_refinement
Step N+2: Unblock(id₁) → (ok, s₃)             -- R8: unblock_refinement
Step N+3: Schedule   → (ok, some id₁, s₄)    -- R6: schedule_refinement (id₁ 被重新选中!)
```
