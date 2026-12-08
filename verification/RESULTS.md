# PACT artifact 验证结果快照

运行时间：2026-12-08。环境：Lean 4.3.0、Lake 5.0.0、Node.js 22，Windows。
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
| RQ2 | theorem/lemma 声明 | 390/390 |
| RQ2 | `sorry`/`axiom`/`admitted` | 0 found |
| RQ2 | `lake build` | exit 0 |
| RQ2 | 变异体拒绝 | 14/14，baseline OK |
| RQ2 | 有界审计 | 3060/3060 轨迹，0 分歧 |
| RQ3 | 故障形态定理 | 9/9 |
| RQ3 | 独立来源标签 | 3/3（Zephyr / ThreadX / Tock） |
| RQ4 | MiniC 精化引理 | 14/14，覆盖 6/6 关注点 |
| RQ4 | 宿主内核源码锚点 | 3/3 |
| RQ4 | 证明模式实例 | 6/6 |
| RQ4 | C guard 抽取定理 | 8/8 |
| RQ4 | C 子集等价引理 | 9/9 |
| RQ5 | 四类耗时 | 见下表 |

## RQ5 实测耗时

| 模式 | 中位数 | 样本（ms） | `config.json` 参考 |
|---|---:|---|---:|
| cold | 11898 ms | 12517, 11876, 11898 | 11155 ms |
| hot | 444 ms | 444, 438, 451 | 473 ms |
| slice（MiniC） | 2181 ms | 2134, 2228, 2181 | 2175 ms |
| audit（Explore） | 5048 ms | 5048 | 5057 ms |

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

## 复核提示

- 若 `lake build` 报 `unknown package 'PACT'`，说明子进程环境块过大；`run.js`
  已自动规避，手工调用时请参照 `MANUAL.md` 的精简环境说明。
- 若变异测试出现异常结果（`SURVIVED` 或 `0 errors`），不要用交互式 shell 直接跑；
  统一用 `node verification/run.js --rq RQ2`。
- 本快照是某次运行记录；评审复核请以当前运行的 `results.json` 为准。
