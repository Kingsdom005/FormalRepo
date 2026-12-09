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
- 传输 credit 单向消耗：成功 send 精确扣减、receive 不改变 credit、任意有限轨迹
  上各域 credit 不超过初值、destroy 清零（`Credit.lean` 的六条机器检查定理）。
- 事件写足迹给出保守的“未改变字段”定理，支撑轨迹级局部非干扰。
- MiniC 对全部 14 个事件构造子都有前向精化引理与拒绝引理；其中六条隔离关键路径
  另有人为编码的宿主 C guard 抽取锚点，机器校验另外覆盖四处生命周期 token 站点
  （共八站、五个宿主 C 文件）。14 个 pattern 实例共用同一个通用轨迹归纳；有界
  穷举审计覆盖 3060 条轨迹且无分歧，14 个变异体全部被证明拒绝。
- ARMv7、AArch64、LoongArch64 作为参数实例满足统一的入口/返回契约；`ArchAxioms`
  四字段接口把解耦定理推广到任意符合接口的参数，并证明模式区分性是忠实解码的
  必要条件。`loongarch_full_trace_replay` 进一步机器检查 LoongArch 在编码、
  帧划分和七个接口机制上都不同于 ARMv7，但同一抽象轨迹的权级投影逐前缀相同。
- `RefinementPattern` 把共同轨迹归纳证明一次并实例化 14 次；最小性定理说明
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
src/PACT/Credit.lean      credit 精确扣减、接收中性与轨迹单调性
src/PACT/Irredundancy.lean 良构字段与架构公理的不可约性（最小充分集）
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
src/PACT/ArchSemantics.lean 七分量架构接口与 LoongArch trace 重放
src/PACT/MiniC.lean       全部 14 类事件的精化引理与轨迹回放
src/PACT/Faults.lean      公开故障形态的负控定理
src/PACT/Explore.lean     有界穷举差分审计
src/PACT/Generic.lean     架构公理接口与必要性结果
src/PACT/Pattern.lean     通用精化模式定理、14 实例与最小性定理
src/PACT/Inheritance.lean 统一继承主定理与 A→B 场景推论
src/PACT/NonInterference.lean  域观察上的轨迹级非干扰
src/PACT/FailureWitness.lean   条件义务的可判定失败构造
src/PACT/PortCost.lean    新架构接入的四义务包与轨迹重放
src/PACT/CExpr.lean       C guard 抽取、交换图与篡改负控
src/PACT/CSubset.lean     Clight 子集逐步等价与组合定理
src/PACT/Scenario.lean    A→B 场景的 #eval 轨迹与六项不变式打表
docs/formalization.md     建模边界与论文性质对照
docs/theorem_inventory.md 定理—源文件—论文性质清单
docs/refinement_slice_results.md  实测数据
scripts/mutation_test.js  变异测试脚本
Dockerfile                锁工具链的容器复现环境
Makefile                  make verify / rq1--rq5 入口
```

## 构建与一键复现

工具链由 `lean-toolchain` 固定为 `leanprover/lean4:v4.3.0`，依赖由
`lake-manifest.json` 锁定；无需 Mathlib，证明只依赖 Lean 内核。

三种等价入口（任选其一）：

```bash
# 1) 本地 Lake
lake build

# 2) Make 入口（推荐，命令与论文 RQ 一一对应）
make build && make verify

# 3) Docker（完全隔离，避免本机环境块 / 代理问题）
docker build -t pact-artifact .
docker run --rm pact-artifact                 # 默认跑 RQ1--RQ5
docker run --rm pact-artifact node verification/run.js --rq RQ2 --json
```

`.github/workflows/verify.yml` 在每次 push/PR 上执行同一条 `lake build` +
`run.js --all` + 增量闭包冒烟检查；`.zenodo.json` 保存归档元数据，投稿时可直接
据此在 Zenodo 建立永久 DOI（当前仓库只提供配置，不预先声称已有 DOI）。
最近一次完整通过的 CI 运行（commit `33bb9c9`）：
https://github.com/Kingsdom005/FormalRepo/actions/runs/48288853926

在 Windows 上若系统环境变量总量过大（约 32KB 环境块上限），Lean 可能无法解析
`import PACT.*`。`verification/run.js` 已自动为子进程构造精简环境；手工调用
`lake build` 时请使用仅含 `PATH`、`HOME`、`USERPROFILE`、`SystemRoot`、
`TEMP`、`TMP` 的环境。

变异测试：

```bash
make mutation          # 等价于 node scripts/mutation_test.js
```

## 分 RQ 验证

论文 RQ1--RQ5 与下列五条命令一一对应，均可独立运行：

| RQ | 论文问题 | 命令 | 通过信号 |
|---|---|---|---|
| RQ1 | 模型表达力 | `make rq1` | 14 事件 / 6 不变式 / 3 架构 / 11 公理 / 5 必要性 |
| RQ2 | 非空洞机器检查 | `make rq2` | 428 声明 / 0 禁用词 / build exit 0 / 14 mutants / 3060 轨迹 |
| RQ3 | 守卫外部有效性 | `make rq3` | 9 fault 定理 / 3 独立来源 |
| RQ4 | 实现继承 | `make rq4` | 16 精化引理 / 7 模式实例 / 8 抽取 / 9 子集 / 3 交换图 / 4 负控 |
| RQ5 | 检查成本与增量性 | `make rq5` | cold / hot / slice / audit 四模式中位耗时 |

`make evidence` 一次性输出 `verification/results.json`；`make verify` 只做
pass/fail 判定，`make evidence` 额外保留机器可读快照。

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

## 可信声明与永久归档

仓库默认构建根不含 `sorry`、`axiom` 或 admitted proof。结论范围是“PACT 核心抽象
层与已实现切片的机器检查证明”，不声称完成任何商用/开源内核 C/汇编的全程序精化。

期刊 artifact 的永久快照建议按如下流程生成（DOI 在投稿接收后注册，勿在正文写占位
DOI）：先 `make evidence` 得到 `verification/results.json`，再对整个 `cores/` 目录
打 tag 并上传到 Zenodo，将返回的 DOI 写入论文的“Data availability”小节和本文件。
本地仓库 URL 与 Zenodo DOI 并存：前者便于复核最新代码，后者保证评审时版本固定。

```bash
git tag -a v1.0-artifact -m "PACT artifact for journal submission"
git push origin v1.0-artifact
# 在 Zenodo 以该 tag 创建 deposition，获取 10.5281/zenodo.XXXXXXX 后回填本文。
```
