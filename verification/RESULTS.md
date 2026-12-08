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
| RQ2 | theorem/lemma 声明 | 332/332 |
| RQ2 | `sorry`/`axiom`/`admitted` | 0 found |
| RQ2 | `lake build` | exit 0 |
| RQ2 | 变异体拒绝 | 8/8，baseline OK |
| RQ2 | 有界审计 | 2801/2801 轨迹，0 分歧 |
| RQ3 | 故障形态定理 | 5/5 |
| RQ3 | 独立来源标签 | 3/3（Zephyr / ThreadX / Tock） |
| RQ4 | MiniC 精化引理 | 8/8 |
| RQ4 | 宿主内核源码锚点 | 3/3 |
| RQ5 | 四类耗时 | 见下表 |

## RQ5 实测耗时

| 模式 | 中位数 | 样本（ms） | 论文参考 |
|---|---:|---|---:|
| cold | 8913 ms | 8913, 8896, 8975 | 10900 ms |
| hot | 403 ms | 403, 420, 397 | 634 ms |
| slice（MiniC） | 1766 ms | 1827, 1766, 1750 | 2310 ms |
| audit（Explore） | 3549 ms | 3549 | 4090 ms |

说明：本脚本用 `spawnSync` 在精简环境下计时，与论文当时的测量路径和机器负载不同，
因此数值不完全一致；RQ5 只报告数字，不做 pass/fail 判定。相对关系
（增量 ≪ 冷构建，审计单独运行更慢）与论文一致。

## 复核提示

- 若 `lake build` 报 `unknown package 'PACT'`，说明子进程环境块过大；`run.js`
  已自动规避，手工调用时请参照 `MANUAL.md` 的精简环境说明。
- 若变异测试出现异常结果（`SURVIVED` 或 `0 errors`），不要用交互式 shell 直接跑；
  统一用 `node verification/run.js --rq RQ2`。
- 本快照是某次运行记录；评审复核请以当前运行的 `results.json` 为准。
