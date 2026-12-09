# PACT artifact 验证结果快照

运行时间：2026-12-08（本次重跑）。环境：Lean 4.3.0、Lake 5.0.0、Node.js 22，Windows。
命令：`node verification/run.js --all --json --repeat 3`。
机器可读原始输出见 `results.json`；复核方法见 `MANUAL.md`。

总体结果：**5/5 RQ 全部 PASS**。

| RQ | 检查项 | 结果 |
|---|---|---|
| RQ1 | 事件构造子 | 14/14 |
| RQ1 | `WellFormed` 字段 | 2/2 |
| RQ1 | 架构实例 | 3/3 |
| RQ1 | 论文 I1--I6 | 6/6 |
| RQ1 | 泛型架构公理定理 | 11/11 |
| RQ1 | 必要性结果定理 | 5/5 |
| RQ1 | 七分量接口字段 | 8/8 |
| RQ1 | 架构语义定理（含 LoongArch replay） | 8/8 |
| RQ1 | 真实 ISA 编码定理 | 5/5 |
| RQ2 | theorem/lemma 声明 | 472/472 |
| RQ2 | `sorry`/`axiom`/`admitted` | 0 found |
| RQ2 | `lake build` | exit 0 |
| RQ2 | 变异体拒绝 | 14/14，baseline OK |
| RQ2 | 有界审计 | 3060/3060 轨迹，0 分歧 |
| RQ3 | 故障形态定理 | 9/9 |
| RQ3 | 独立来源标签 | 3/3（Zephyr / ThreadX / Tock） |
| RQ4 | MiniC 精化引理 | 30/30，覆盖全部 14 个事件构造子；14 个 pattern 实例 |
| RQ4 | 论文中的宿主源码锚点路径 | 5/5 |
| RQ4 | 证明模式实例 | 14/14 |
| RQ4 | C guard 抽取定理 | 8/8 |
| RQ4 | C 子集等价引理 | 9/9 |
| RQ4 | 抽取–精化交换图定理 | 3/3 |
| RQ4 | 负控定理 | 4/4 |
| RQ5 | 四类耗时 | 见下表 |

## RQ5 实测耗时

| 模式 | 中位数 | 样本（ms） | `config.json` 参考 |
|---|---:|---|---:|
| cold | 18225 ms | 17835, 18286, 18225 | 19397 ms |
| hot | 744 ms | 744, 675, 750 | 865 ms |
| slice（MiniC） | 3636 ms | 3636, 3842, 3458 | 4311 ms |
| audit（Explore） | 5910 ms | 5910 | 6193 ms |

说明：RQ5 只报告数字，不做 pass/fail 判定。绝对数值受机器负载与测量路径影响；
相对关系（hot ≪ cold，audit 单独运行更慢）与论文记录一致。

## 本批改动对证据的扩充

### 六条路径的 S→P 证明（前一批）
- MiniC 从 3 条切片扩到 6 条：新增 `cadmit`、`cswitch`、`csyscallEnter` 的成功步
  前向模拟与拒绝步无后继，并把 `mixed_trace_lifts` 扩为六路归纳。
- `CState.active : Bool` 升级为 `CState.domains : DomainId → DomainState`，
  使 admit 能区分 `.absent` 与 `.dead`；`R_C` 相应改为逐字段相等。
- 有界审计在原 2801 条 send/map/destroy 轨迹之外新增 259 条控制路径轨迹
  （6 个动作、深度 0--3）：共 3060 条，零分歧。
- 变异测试从 8 个扩到 14 个（M9--M14 覆盖 admit/switch/syscall/`R_C` 域字段/
  destroy 上下文回收），14/14 被拒绝。
- 故障负控从 5 条扩到 9 条，新增三个公开来源：CVE-2026-9771、CVE-2026-94192、
  CVE-2026-95108。

### CCF-A 概念与实现级补强（本批）
- **泛型架构公理**（`Generic.lean`）：`ArchAxioms` 四字段接口使解码忠实性与
  架构独立性定理对任意符合接口的参数记录成立；三个 ISA 是实例，新增 ISA 只需
  证明四个初等义务。
- **必要性结果**（`Generic.lean`）：去掉证明字段的 `RawArchParams` 上证明
  「忠实解码 ⟺ 模式数不同」；模式数相等时用户态被解码为核心态。11 条公理定理、
  5 条必要性定理。
- **证明模式定理**（`Pattern.lean`）：把六条路径共有的「单步模拟 + 拒绝无后继 +
  拒绝空操作」打包为 `RefinementPattern`，一次证明通用轨迹提升，6 个实例复用。
- **C guard 机器抽取**（`CExpr.lean`）：C 表达式 AST + 全求值器，5 个 guarded 路径
  的抽取等价（soundness + completeness），源码站点作为数据附在原子上。
- **C 子集语义等价与组合**（`CSubset.lean`）：Clight 风格语句执行器与六条 MiniC
  规则逐步等价，结合模式定理得有限序列下的契约保持组合定理。9 条等价/组合引理。

### 审稿攻击点加固（本批）
- **模式非平凡性**（`Pattern.lean`）：设计好六条路径的模式定理之后，新增第 7 条
  从未参与设计的 `receive` 路径（`MiniC.lean` 的 `creceive_step_simulates` 与
  `creceive_reject_no_successor`），`receivePattern` 直接实例化同一结构并通过
  `pattern_iter_lifts` 提升，证明模式对新路径有预测力，不只是六条证明的重新打包。
  另加两条最小性定理：`reject_with_side_effect_is_not_noop` 说明带副作用的拒绝步
  不是空操作；`reject_premise_requires_noop` 说明 `step_rejects` 的前提已假设
  no-op 形态，故 `step_reject_noop` 字段不可省略。
- **抽取非同义反复**（`CExpr.lean`）：三条交换图定理（`extracted_send_enables_abstract`、
  `extracted_map_enables_abstract`、`extracted_switch_enables_abstract`）把机器抽取的
  C 表达式直接接到抽象规则的启用条件上，而非只接到 proof-level guard。两条负控定理
  （`tampered_send_guard_detected`、`tampered_and_correct_guards_differ`）构造一个删去
  credit 合取的篡改表达式，证明存在具体状态使其求值为真、正确抽取求值为假且抽象 send
  被拒绝：篡改在模型中可观测。
- 规模从 390 声明 / 5312 行增至 **472 声明 / 7292 行**；`lake build` 全绿，
  零 `sorry/axiom/admitted`。

### B 组 CCF-A 理论补强（本批）
- **B5 统一主定理**（`Inheritance.lean`，4 定理）：`checked_extraction_implies_inheritance` 把
  `ArchAxioms`、guard 抽取、pattern lift、`R_C` 模拟与有限轨迹收敛成一条编号定理；
  `scenario_AB_inheritance` 在 A→B 的 map/send/destroy 序列上实例化。`extracted_send_guard_feeds_inheritance`
  把机器抽取的 C guard 接到主定理入口。
- **B6 trace-level non-interference**（`NonInterference.lean`，新增 4 中心定理）：定义域观察 `obsEq`/`runningIn`
  与静态足迹 `eventWritesObs`，`trace_preserves_obs` 对任意长度轨迹证明观察不变；
  预算与运行位分量分别有 `observe_budget_trace_preserved` / `observe_running_trace_preserved`。
  三条 discharged 路径的 disjointness 前提有专定理。
- **B7 失败构造**（`FailureWitness.lean`，7 定理）：`lift_premise_fields` 展示 `R_C` 七字段都是提升前提；
  `budget_field_not_derivable_from_others` 证明缺字段无法推出对应；`single_step_failure_witness` 给出
  长度 1 的具体反例（具体 guard 接受、抽象拒绝），把条件义务变成可判定失败。
- **B8 接入成本**（`PortCost.lean`，7 定理）：`NewPort` 打包四项初等义务，任一新 ISA 自动继承
  解码忠实、跨架构一致与主定理的轨迹继承；`port_trace_replay` 证明抽象轨迹在任意两端口上重放一致；
  `no_port_for_collapsed_arch` 说明模式数相等时无法建包。
- verification 新增四项检查（mainInheritanceTheorems=3、traceNITheorems=4、failureWitnessTheorems=7、
  portCostTheorems=7），`declarations` 428→472（含架构语义、预算守恒、全事件类切片、不可约性与 LoongArch replay）；5/5 PASS。

### 架构实例做实（本批）
- `Arch.lean` 把三 ISA 的 mode 编码改为真实值：ARMv7 CPSR.M USR=16/SVC=19、
  AArch64 CurrentEL.EL 0/1、LoongArch64 CSR.CRMD.PLV PLV3=3/PLV0=0。
  `privilege_ordering_differs` 机器检查了 LoongArch64 上特权方向反转这一真实差异。
- 新增 `ArchSemantics.lean`：七分量接口 `ArchSemantics` 以数据形式承载
  mu_priv/trap/ret/rootop/ctx/perm/tlb，`three_semantics_distinct` 检查三端口确实不同，
  `replay_privileges_independent` 与 `three_semantics_replay` 证明同一抽象轨迹在
  三端口上产生相同的特权投影。
- RQ1 新增三项检查：interface fields=8、semantics theorems=5、real encoding theorems=5。

## 增量影响实验（RQ5 change-set）

`node verification/incremental_study.js --repeat 3 --json` 的实测（2026-12-09，
同一 i9-13900HX / Lean 4.3.0 环境，原始输出 `incremental_results.json`）：

| 变更站点 | 依赖闭包 | 未受影响 | 闭包重检中位 |
|---|---:|---:|---:|
| `PACT.Semantics` 的 `sendCapacity` guard | 20/27 | 7/27 | 15164 ms |
| `PACT.PortCost` 的端口包定理 | 1/27 | 26/27 | 653 ms |

全树 27 模块，全量冷构建中位 19.15 s。结论：重检集合由 import 依赖图的
位置决定，叶子改动只重检自身（653 ms ≈ hot build），基础 guard 改动影响
20 个模块，闭包重检 15.16 s 仍低于全量冷构建。脚本结束后已恢复完整构建。
这是对论文 RQ5「增量成本可预测」主张的补充证据，不是运行时性能声明。

## 契约不可约性（回应"标准件拼装"质疑）

`src/PACT/Irredundancy.lean` 机器检查契约的每个字段都是必要的：

- 良构性两字段互相不可推出：`danglingThreadState`（线程绑定死域但上下文为
  kernel）满足 `ContextConsistent` 却违反 `ThreadsActive`；
  `staleContextState`（运行上下文指向别的域）满足 `ThreadsActive` 却违反
  `ContextConsistent`。结论 `wellformed_fields_individually_necessary`。
- 架构四公理各自去掉都产生具体失效：`zeroPageArch` 使所有地址坍缩到同一
  frame，`zeroRegArch` 使所有寄存器越界，`zeroWalkArch` 使页表遍历零层，
  连同 `Generic.lean` 的模式坍缩见证，合为
  `arch_obligations_individually_necessary`。

这把"不变量合取"提升为"机器检查的最小充分集"：不是条件更多，而是每个
条件都被证明为其所支持的保护判断所必需。

## Guard 源码锚定自动校验

`verification/guard_anchor_check.js`（`make anchor`）直接读取宿主 RTEMS 树的
五个 C 文件、八个保护站点，机器抽取各站点的保护 token 并与版本化期望表比对。
本次实测 8/8 站点匹配：syscall 的编号上下界、space 的区间检查与双向对齐、
exit 的所有权门控与两次释放、任务头的 PID/地址空间字段、空间创建/释放的空指针
和 ASID 门控、任务注册的 PID 上下界与安装/清除、退出清理的 clone 与 eid 门控。
结果存于 `verification/guard_anchor_results.json`。后四站是生命周期 token 锚点，
不纳入 `CExpr.lean` 的 guard 抽取等价声明。

- 仍人工：站点选择与期望模式编写。
- 已机器化：真实源码中保护 token 是否仍存在；源码 guard 被删除/改名/取反会
  报错。
- 不等于验证过的 C 翻译器：保留 token 但改变组合方式的源码改动仍需人工复核。

## CI 实跑记录

`.github/workflows/verify.yml` 在 push/PR 上运行 `lake build`、`run.js --all`
和增量闭包冒烟。CI 工作区只有本仓库，因此 `run.js` 对论文源路径回退到
`verification/paper_anchor_snapshot.tex`（五个锚点路径字符串）；本地运行仍读
同级论文仓库的实时 `manuscript.tex`。该快照只用于 RQ4 的路径计数，不替代
`make anchor` 对真实宿主 C 源码的 8/8 检查。

## 复核提示

- 若 `lake build` 报 `unknown package 'PACT'`，说明子进程环境块过大；`run.js`
  已自动规避，手工调用时请参照 `MANUAL.md` 的精简环境说明。
- 若变异测试出现异常结果（`SURVIVED` 或 `0 errors`），不要用交互式 shell 直接跑；
  统一用 `node verification/run.js --rq RQ2`。
- 本快照是某次运行记录；评审复核请以当前运行的 `results.json` 为准。
