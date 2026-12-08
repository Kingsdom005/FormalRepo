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
| RQ2 | theorem/lemma 声明 | 349/349 |
| RQ2 | `sorry`/`axiom`/`admitted` | 0 found |
| RQ2 | `lake build` | exit 0 |
| RQ2 | 变异体拒绝 | 14/14，baseline OK |
| RQ2 | 有界审计 | 3060/3060 轨迹，0 分歧 |
| RQ3 | 故障形态定理 | 9/9 |
| RQ3 | 独立来源标签 | 3/3（Zephyr / ThreadX / Tock） |
| RQ4 | MiniC 精化引理 | 14/14，覆盖 6/6 关注点 |
| RQ4 | 宿主内核源码锚点 | 3/3 |
| RQ5 | 四类耗时 | 见下表 |

## RQ5 实测耗时

| 模式 | 中位数 | 样本（ms） | 论文测量轮次 |
|---|---:|---|---:|
| cold | 10998 ms | 10998, 11240, 10991 | 11155 ms |
| hot | 457 ms | 433, 485, 457 | 473 ms |
| slice（MiniC） | 2259 ms | 2403, 2210, 2259 | 2175 ms |
| audit（Explore） | 5232 ms | 5232 | 5057 ms |

说明：RQ5 只报告数字，不做 pass/fail 判定。本表是刷新 `results.json` 时的最新一轮
实测；论文与 `config.json` 记录的是另一轮同口径测量（每条三项取中位数），绝对数值
受机器负载影响，两轮的相对关系（hot ≪ cold，audit 单独运行更慢）一致。

## 本批改动对证据的扩充

- MiniC 从 3 条切片扩到 6 条：新增 `cadmit`、`cswitch`、`csyscallEnter` 的成功步
  前向模拟与拒绝步无后继，并把 `mixed_trace_lifts` 扩为六路归纳。
- `CState.active : Bool` 升级为 `CState.domains : DomainId → DomainState`，
  使 admit 能区分 `.absent` 与 `.dead`；`R_C` 相应改为逐字段相等。
- 有界审计在原 2801 条 send/map/destroy 轨迹之外新增 259 条控制路径轨迹
  （6 个动作、深度 0--3）：共 3060 条，零分歧。
- 变异测试从 8 个扩到 14 个，新增的 M9--M14 覆盖 admit 守卫、switch 的两个
  守卫、syscall 进入方向、`R_C` 域字段与 destroy 的上下文回收；14/14 被拒绝。
- 故障负控从 5 条扩到 9 条，新增三个公开来源：CVE-2026-9771、CVE-2026-94192、
  CVE-2026-95108。

## 复核提示

- 若 `lake build` 报 `unknown package 'PACT'`，说明子进程环境块过大；`run.js`
  已自动规避，手工调用时请参照 `MANUAL.md` 的精简环境说明。
- 若变异测试出现异常结果（`SURVIVED` 或 `0 errors`），不要用交互式 shell 直接跑；
  统一用 `node verification/run.js --rq RQ2`。
- 本快照是某次运行记录；评审复核请以当前运行的 `results.json` 为准。
