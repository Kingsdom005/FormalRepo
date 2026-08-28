# LARTS-UEM 形式化设计说明

## 1. 验证边界

证明覆盖大论文第2章中三类相互耦合的安全边界：执行域/线程绑定、DMC 资源契约和
DCC 槽位所有权。模型事件包括域准入、线程生成与停止、资源分配与释放、私有页映射
与解除、槽位发送/接收/回收、上下文切换、系统调用进入/返回和域销毁。

不在当前机器证明范围内的对象包括弱内存、多核中断嵌套、设备 DMA、具体调度策略
的全局可调度性，以及 RTEMS C/汇编实现的逐语句语义。相关结论必须作为环境假设或
后续精化义务陈述。

## 2. 方法创新

### 2.1 表示不变式与归纳不变式分层

预算、页归属和槽位归属采用细化的数据表示：活动预算携带
`used <= reserved <= limit` 的证明，页和槽位由互斥代数构造子表示。因此，预算越界
和槽位多重所有者在模型状态中不可构造。线程—活动域关系、用户上下文一致性等跨组件
约束则由 `WellFormed` 表示，并对可执行事件函数证明单步保持和有限轨迹保持。

这种“局部性质按构造成立、全局性质按轨迹归纳”的组合比把所有条件堆入单一谓词更
适合演进：新增事件首先必须构造合法局部状态，再承担明确的跨组件证明义务。

### 2.2 拒绝路径的无副作用由结果类型保证

`Outcome.rejected` 不携带后继状态，解释函数只能返回输入状态。因此错误路径无副作用
不是对每条错误码重复证明的偶然事实，而是结果类型的统一语义定理
`rejected_is_noop`。这对应 LARTS 在容量超限、非法句柄和非法状态下的确定拒绝策略。

### 2.3 双证明助理交叉复核

Lean 版本负责更丰富的组合状态、线程/上下文一致性和任意事件轨迹归纳；Coq 版本从零
定义预算、页面和槽位语义，独立证明预算保持、所有权迁移与回收后置条件。两者共享
论文级契约，不共享生成代码或证明项。该做法可以发现依赖某一语言表示技巧才成立的
陈述，同时避免把“双工具”夸大为完整实现级认证。

## 3. 与论文六项不变式的关系

| 论文性质 | 机器表示或定理 | 当前边界 |
|---|---|---|
| I1 唯一域归属 | `State.threads` 为函数；`ThreadsActive` | 活动线程至多映射到一个活动域 |
| I2 保护上下文一致 | `ContextConsistent`、`context_thread_active` | 用户上下文中的线程与域绑定一致 |
| I3 空间隔离 | `PageOwner`、`private_page_isolation` | 私有页和内核页的访问判定 |
| I4 槽位唯一所有权 | `SlotOwner`、Coq 发送/接收定理 | 单槽位协议，不含任意共享指针 |
| I5 契约预算有界 | Lean `DomainState.active` 证明字段；Coq `budget_ok` | 标量资源；向量资源按分量推广 |
| I6 回收完整性 | `destroy_establishes_reclamation`、Coq `clear_*_reclaims` | 域相关线程、页、槽位和预算 |

## 4. LARTS 参考实现依据

参考归档：`F:\masterGame\rtems-rtp_user_lyq_0606-3096dfb8bfc49a0b54f62912f2f0b45a8334a19d.zip`。

当前模型重点参考归档中的以下接口族，而不要求形式状态与 C 结构逐字段同构：

- `cpukit/include/rtems/enhancetask/enhance_t.h`：增强线程与进程关联；
- `cpukit/include/rtems/enhancetask/space/rtems_mmspace.h`：独立地址空间和映射；
- `cpukit/include/rtems/enhancetask/kernel/rtems_context.h`：用户/内核上下文；
- `cpukit/include/rtems/enhancetask/kernel/rtems_syscall*.h` 与
  `cpukit/librtp/kernel/rtems_syscall.c`：统一系统调用边界；
- `cpukit/librtp/classic/rtemsenhance*.c`：克隆、执行、退出与回收路径；
- `cpukit/librtp/loader/*`：ELF 规划、装载和提交边界。

后续精化工作应围绕这些稳定接口建立抽象函数，而不是把整个 RTEMS 数据结构直接搬入
证明助理。
