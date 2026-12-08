# PACT artifact 人工验证手册

本目录把论文中 RQ1--RQ5 的证据映射为可复现的命令和人工核查步骤。机器可读配置见
`config.json`；统一入口为 `run.js`。所有命令在仓库根目录 `cores/` 下执行。

## 0. 前置条件与运行方式

- Lean `v4.3.0`（`lean-toolchain`）、Lake `5.0.0`、Node.js 18+。
- 一键跑全部分项（约 1 分钟，其中 RQ5 含三次冷构建）：

  ```bash
  node verification/run.js --all
  ```

- 单项运行：

  ```bash
  node verification/run.js --rq RQ1
  node verification/run.js --rq RQ2 --json
  node verification/run.js --rq RQ5 --repeat 3
  ```

- 列出全部 RQ：`node verification/run.js --list`。
- `--json` 输出结构化结果，便于粘贴到评审材料；`--repeat N` 控制 RQ5 除 audit 外
  每种模式的重复次数（默认 3）。

**Windows 环境说明**：系统环境块约 36KB 时 Lean 会报 `unknown package 'PACT'`。
`run.js` 已自动为子进程构造精简环境（仅 `PATH/HOME/USERPROFILE/SystemRoot/TEMP/TMP`），
无需手工 `env -i`。若 manually 调用 `lake build`，请使用同样的精简环境。

## 1. RQ1 — 表达力

**命令**：`node verification/run.js --rq RQ1`

**期望**：`event constructors 14/14`、`WellFormed fields 2/2`、
`architecture instances 3/3`、`paper invariants I1-I6 6/6`。

**人工核查**：

1. 打开 `src/PACT/Semantics.lean`，定位 `inductive Event where`，逐行数
   `| admit ...` 到 `| destroy ...`，确认 14 个构造子且每个都有 guard 与后继状态。
2. 打开 `src/PACT/Safety.lean`，定位 `structure WellFormed`，确认两个字段
   `threadsActive` 与 `contextConsistent`；再核对 `docs/formalization.md` 第 3 节表中
   I1--I6 六行，确认每个论文性质都有机器表示或定理。
3. 打开 `src/PACT/Arch.lean`，确认 `armv7`、`aarch64`、`loongarch64` 三个
   `ArchParams` 实例，并确认它们没有给 State 增加新字段。

**判定**：四项计数全部吻合即通过。RQ1 只覆盖“能改变保护或资源状态的事件”，
普通指令作为 silent step 不在模型内。

## 2. RQ2 — 非空洞的机器检查

**命令**：`node verification/run.js --rq RQ2`

**期望**：`332/332` 声明、`0 found` 禁用词、`lake build` exit 0、
`8/8` mutants rejected 且 `baseline OK`、`2801/2801` traces、0 disagreements。

**人工核查**：

1. 运行 `lake build`（或由脚本代跑），确认无 error。
2. 搜索源码中的 `sorry`、`axiom`、`admitted`，应为空；`.admit` 是事件构造子，
   不是证明空洞。
3. 查看 `scripts/mutation_test.js` 的 8 个 mutant 名称与论文表格一致；脚本输出中
   每个 mutant 应显示 `REJECTED (good, N errors)`，最后一行 `Baseline compiles: YES`。
4. 单独运行 `lake env lean -R src src/PACT/Explore.lean`，确认输出五组
   `(1,0) (7,0) (49,0) (343,0) (2401,0)`，第二列全为 0，最后一行 `false`
   说明负控在初始状态即被拒绝，审计不是空转。

**失败排查**：若 mutants 显示 `SURVIVED`，多半是 shell 干扰；脚本已改用
`spawnSync` 直接调用。若显示 `REJECTED (good, 0 errors)` 且 baseline NO，
说明 `lake env lean` 没有真正执行，检查是否误用了交互式 `cmd.exe`。

## 3. RQ3 — 守卫的外部有效性

**命令**：`node verification/run.js --rq RQ3`

**期望**：`5/5` fault 定理、`3/3` 独立来源标签（Zephyr / ThreadX / Tock）。

**人工核查**：

1. 打开 `src/PACT/Faults.lean`，逐条阅读 5 个定理：每条证明“错误的守卫接受了
   某个输入，而正确的 PACT 规则拒绝同一输入，且后继违反不变式”。
2. 对照文档 `docs/refinement_slice_results.md` 的 fault-shape 表，确认三个来源
   是公开报告且 root cause 是保护/所有权/资源状态上的错误守卫。
3. 检查论文没有声称 PACT 发现了这些漏洞，也没有声称 vendor kernel 的性质被证明。

**判定**：定理数、来源标签数吻合，且文档表述保持负控口径。

## 4. RQ4 — 实现继承

**命令**：`node verification/run.js --rq RQ4`

**期望**：`8/8` MiniC 精化引理、`3/3` 宿主内核源码锚点。

**人工核查**：

1. 打开 `src/PACT/MiniC.lean`，定位 8 条定理：
   `csend_step_simulates`、`csend_reject_no_successor`、`cmap_step_simulates`、
   `cmap_reject_no_successor`、`cdestroy_step_simulates`、`cdestroy_reclaims`、
   `csend_trace_lifts`、`mixed_trace_lifts`。
2. 对照论文 §VI-C 与 `manuscript.tex` 中的源码锚点：
   `cpukit/libenhance/kernel/rtems_syscall.c`、
   `cpukit/libenhance/space/rtems_mmspace.c`、
   `cpukit/libenhance/classic/rtemsenhanceexit.c`；确认每个投影都有可识别的 C 表达式。
3. 检查边界：只 discharge 3/6 隔离关注点；其余 11 类事件、弱内存和 DMA 仍留在
   条件精化义务中。

**判定**：引理与锚点齐全，且没有把“三条切片”表述为“已验证内核”。

## 5. RQ5 — 检查成本与增量性

**命令**：`node verification/run.js --rq RQ5 --repeat 3`

**期望**：输出 cold / hot / slice / audit 四种模式的中位耗时与样本；脚本不做
pass/fail 判定，因为时间依赖机器与负载。`config.json` 中的
`expectedTimingsMs` 只是论文 10.90s / 634ms / 2.31s / 4.09s 的参考值。

**人工核查**：

1. 确认 cold 是 `lake clean` 后紧接 `lake build`；hot 是构建树已最新时的
   `lake build`；slice 只检查 `src/PACT/MiniC.lean`；audit 只检查
   `src/PACT/Explore.lean`。
2. 在同一台机器上按论文方法重复 3--5 次取中位数，与论文表格比较数量级和
   “增量 < 冷构建 < 冷构建 + 审计”的相对关系。
3. 说明这些是单机工程数字，不是系统运行时性能声明。

## 6. 结果记录

`RESULTS.md` 是运行 `node verification/run.js --all --json` 后整理的实测快照。
评审复核时请以当前运行的输出为准；若数字与快照不同，先检查 Lean/Lake/Node 版本
与机器负载，再判断是否存在真实回归。
