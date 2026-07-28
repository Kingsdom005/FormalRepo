# Expert: RTEMS DPS 调度器的 UEM 形式化验证体系

## 概述

本项目基于 **RTEMS 微内核**（`rtems-rtp_user_lyq_0606`）的**确定性优先级调度器（DPS）**，
使用 **Lean 4** 和 **UEM（统一执行模型）** 方法论，构建完整的大论文形式化验证体系。

## 目标

对 RTEMS 调度器的 **8 大类 55+ 条性质** 进行机器可检查的形式化证明：

| 类别 | 编号 | 数量 | 说明 |
|------|------|------|------|
| 结构不变量 | I1-I10 | 10 | 键唯一、域等价、三态互斥、位图一致性等 |
| 状态机性质 | SM1-SM5 | 5 | 良构性、确定性、完备性、幂等性 |
| 调度正确性 | SC1-SC8 | 8 | 最高优先级选中、FIFO、抢占、Yield 重排等 |
| 安全性属性 | SF1-SF6 | 6 | Running 唯一、三态分割、有界、错误无影响等 |
| 活性属性 | LV1-LV4 | 4 | 调度可达、非阻塞、无死锁、弱公平 |
| 精化仿真 | R1-R11 | 11 | 抽象关系 R + 6 个操作的前向仿真 |
| RTEMS 特有 | RT1-RT6 | 6 | Generic_block 分解、Update_heir 语义、抢占条件等 |
| 组合归纳 | CP1-CP5 | 5 | 不变量归纳性、可达状态有效、传递闭包保持 |

## 目录结构

```
Expert/
├── lakefile.lean           -- Lake 构建配置
├── lean-toolchain          -- Lean 版本锁定 (v4.3.0)
├── README.md               -- 本文件
│
├── src/
│   ├── UEM.lean            -- 主入口 (导入全部模块, #check 定理汇总)
│   ├── Core/               -- 核心 UEM 抽象层
│   │   ├── uem_types.lean      -- 类型定义 (State/Event/Status/Priority)
│   │   ├── uem_invariants.lean -- 不变量 I1-I10 定义
│   │   └── uem_events.lean     -- 事件分发器与轨迹生成
│   ├── Transitions/        -- 迁移函数
│   │   └── uem_transitions.lean -- 6 个可计算迁移函数
│   ├── Proofs/             -- 定理证明 (~55 条)
│   │   └── uem_theorems.lean    -- 全部抽象层定理
│   ├── Refinement/         -- RTEMS 具体层 + 精化
│   │   ├── rtems_types.lean     -- 位图/链表/具体状态
│   │   ├── rtems_mapping.lean   -- 抽象关系 R (R1-R5)
│   │   └── rtems_refinement.lean -- 精化定理 + RTEMS 特有性质
│   └── Evaluation/         -- 运行时校验
│       └── uem_eval.lean       -- #eval 轨迹执行
│
└── docs/                   -- 论文文档
    ├── thesis_formalization.md  -- 第三章素材
    ├── rtems_mapping_detail.md  -- RTEMS→UEM 源码映射
    └── theorem_checklist.md     -- 定理完整清单
```

## 与其他代码的关系

```
ready_queue_demo/model_check.py     -- Python 参考模型 (语义对齐基准)
ready_queue_demo/uem.lean          -- 已有基础版本 (391 行, 提取核心逻辑)
axiom/src/uem/                     -- 通用 OS UEM 框架 (更大范围, 不同类型)
rtems-rtp_user_lyq_0606/cpukit/    -- RTEMS 源码 (形式化目标)
```

## 构建

```bash
# 需要 Lean 4 工具链 (elan 管理)
lake update
lake build
lake exe c
```

## 环境

- Lean 4 (v4.x, elan 管理)
- Lake (Lean 项目管理工具)
- 零外部依赖 (无 Mathlib)

## 论文对应

本工作服务于论文:
> **基于 RTEMS 微内核的嵌入式轻量级进程多架构适配的研究与实现**

主要支撑:
- **第三章**: 形式化方法 (UEM 定义 / 不变量 / 正确性证明 / 精化关系)
- **第四章**: RTEMS 调度器实现 (具体数据结构 / 操作语义 / 源码映射)
- **第五章**: 验证与评估 (定理统计 / 运行时校验 / 交叉验证)
