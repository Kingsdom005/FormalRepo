# LARTS 统一执行模型的双证明助理形式化

本仓库为大论文中的 LARTS（Language-Aided Runtime for Real-Time and Secure
Systems）形式化工作提供可执行、可复核的证据。当前版本使用 Lean 4.3 对统一执行
模型（UEM）的跨组件状态与执行轨迹进行验证，并使用 Coq 8.18 对资源契约和所有权
协议进行独立复核。

形式化边界有意小于“完整操作系统验证”：证明对象是论文第2章中会改变保护状态的
核心事件，而不是 RTEMS 的全部 C/汇编代码。LARTS 原型源码用于确定状态字段、事件
边界和实现映射，不被直接等同为已证明实现。

## 已机器检查的核心结论

- 资源预算由精化类型保证 `used <= reserved <= limit`；成功分配和释放保持该关系。
- 私有页只能由所有域访问，内核页对用户域不可访问。
- DCC 槽位只能处于 `free`、`held d` 或 `inTransit src dst` 之一；发送与接收精确迁移所有权。
- 系统调用进入只能落入内核上下文，返回必须绑定到活动域中的既有线程。
- 销毁域会原子清除该域的线程、私有/共享页和传输中槽位。
- Lean 中的每个可接受事件以及任意有限事件轨迹都保持跨组件良构性。
- Coq 独立证明预算轨迹不变式、私有页隔离、槽位传输真实性和回收后置条件。
- 事件写足迹分别覆盖域、线程、页面、槽位和处理器上下文；Lean 与 Coq 的局部框架
  定理证明预算、映射、生成和发送操作不会改写足迹外对象，为局部非干扰与实现精化
  提供可组合接口。

## 目录

```text
src/LARTS/Core.lean        Lean 状态空间与类型级不变式
src/LARTS/Semantics.lean   Lean 可执行小步语义
src/LARTS/Safety.lean      Lean 局部、单步与轨迹定理
src/LARTS/Footprint.lean   Lean 事件写足迹与局部非干扰定理
coq/LARTS_UEM.v            Coq 独立语义核与证明
docs/formalization.md      建模边界、创新点和论文映射
docs/theorem_inventory.md  定理—源文件—论文性质对照表
scripts/build-coq.ps1      固定 Coq 8.18 WSL 构建入口
```

## 构建

Lean：

```powershell
lake build
```

Coq：

```powershell
.\scripts\build-coq.ps1
```

Coq 构建脚本默认使用 WSL Ubuntu 中的用户级运行时
`/home/liyanqi/.local/coq-8.18-larts`。该运行时不纳入仓库；证明源文件和版本要求均
纳入版本控制。

## 可信声明

仓库默认构建根不含 `sorry`、`axiom` 或 `Admitted`。历史首版中未完成的调度器草稿
已从当前树移除，但仍可由 Git 历史恢复。当前结论是“UEM 核心抽象层的机器检查
证明”，不声称已经完成 RTEMS C/汇编到 UEM 的全程序精化。
