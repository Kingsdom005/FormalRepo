# PACT 形式化验证仓库

PACT（Protection-Aware Contracted Transition model，保护感知契约化迁移模型）
的可机器检查语义核。全部证明使用 Lean 4.3 完成，仓库中不含 Coq 源码，也不依赖
Mathlib 或外部 tactic 包。

验证边界有意小于“完整操作系统验证”：证明对象是改变保护状态的核心事件及其
小步语义，而不是任何具体系统的全部 C/汇编代码。参考实现只用于确定状态字段、
事件边界和精化路径，不等同于已证明实现。

## 已机器检查的核心结论

- 资源预算由精化类型保证 `used <= reserved <= limit`；成功分配和释放保持该关系。
- 私有页只能由所属域访问，内核页对用户域不可访问。
- 槽位只能处于 `free`、`held d` 或 `inTransit src dst`；发送与接收精确迁移所有权。
- 系统调用进入只能落入内核上下文，返回必须绑定到活动域中的既有线程。
- 销毁域会原子清除该域的线程、页面、槽位、队列和预算。
- 每个可接受事件以及任意有限事件轨迹都保持跨组件良构性。
- 事件写足迹给出保守的“未改变字段”定理，支撑轨迹级局部非干扰。
- MiniC 的 admit / switch / syscall / map / send / destroy 六条切片具有前向精化
  引理；有界穷举审计覆盖 3060 条轨迹且无分歧，14 个变异体全部被证明拒绝。
- ARMv7、AArch64、LoongArch64 作为参数实例满足统一的入口/返回契约；`ArchAxioms`
  四字段接口把解耦定理推广到任意符合接口的参数，并证明模式区分性是忠实解码的
  必要条件。
- `RefinementPattern` 把六条路径共有的轨迹归纳证明一次并实例化七次（第七条
  `receive` 路径在模式定好之后才加入，用于验证模式的可扩展性）；最小性定理说明
  三项义务不可省。
- C 表达式抽取给出 guard 的双向抽取等价，并由交换图定理接到抽象规则的启用条件；
  篡改 guard 的负控定理证明抽取不是同义反复。Clight 子集执行给出逐步等价 +
  有限序列组合定理。

## 目录

```text
src/PACT.lean             公共根：导入全部已检查模块
src/PACT/Core.lean        类型化状态空间与构造性不变式
src/PACT/Semantics.lean   可执行小步语义
src/PACT/Safety.lean      单步与轨迹安全定理
src/PACT/Footprint.lean   写足迹与局部框架性质
src/PACT/NonInterference.lean  轨迹级非干扰
src/PACT/Machine.lean     字内存、寄存器与区域模型
src/PACT/Heap.lean        有界首次适配分配器
src/PACT/Paging.lean      页表、权限与隔离
src/PACT/Scheduler.lean   运行队列与调度良构性
src/PACT/Interrupts.lean  中断向量、屏蔽与临界区
src/PACT/Kernel.lean      集成具体内核状态与 kstep
src/PACT/KernelRefine.lean    抽象关系 R_K 与前向模拟
src/PACT/Arch.lean        三种架构参数与解耦定理
src/PACT/MiniC.lean       六条精化路径 + receive 扩展性路径与轨迹回放
src/PACT/Faults.lean      公开故障形态的负控定理
src/PACT/Explore.lean     有界穷举差分审计
src/PACT/Generic.lean     架构公理接口与必要性结果
src/PACT/Pattern.lean     通用精化模式定理、七实例与最小性定理
src/PACT/CExpr.lean       C guard 抽取、交换图与篡改负控
src/PACT/CSubset.lean     Clight 子集逐步等价与组合定理
docs/formalization.md     建模边界与论文性质对照
docs/theorem_inventory.md 定理—源文件—论文性质清单
docs/refinement_slice_results.md  实测数据
scripts/mutation_test.js  变异测试脚本
```

## 构建

```bash
lake build
```

在 Windows 上若系统环境变量总量过大（约 32KB 环境块上限），Lean 可能无法解析
`import PACT.*`。此时使用仅含 `PATH`、`HOME`、`USERPROFILE`、`SystemRoot`、
`TEMP`、`TMP` 的精简环境运行即可。

变异测试：

```bash
node scripts/mutation_test.js
```

## 分 RQ 验证

`verification/` 提供 artifact 的可复现运行配置与人工核查手册：

```bash
node verification/run.js --all              # RQ1--RQ5 全部检查
node verification/run.js --rq RQ2 --json    # 单项，结构化输出
node verification/run.js --list             # 列出 RQ
node verification/run.js --rq RQ5 --repeat 3
```

- `verification/config.json`：RQ → artefact → 命令 → 期望信号；
- `verification/run.js`：统一入口，自动封装 Windows 精简环境；
- `verification/MANUAL.md`：每个 RQ 的人工核查步骤与失败排查；
- `verification/RESULTS.md`、`results.json`：一次全量运行的实测快照。

## 可信声明

仓库默认构建根不含 `sorry`、`axiom` 或 admitted proof。结论范围是“PACT 核心抽象
层与已实现切片的机器检查证明”，不声称完成任何商用/开源内核 C/汇编的全程序精化。
