> [!IMPORTANT]
> **本仓库已合并，不再作为独立项目维护。**
>
> 请使用统一仓库：**[GFRIEND-Eunha-Yuju/1-plus-1.7](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.7)**。
> 两个仓库原先保存完全相同的 V7 源码；[合并提交](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.7/commit/d20807b5e1a256911e334e7ce5c363c869872d57) 已保留双方发布历史。
> 本仓库仅保留为只读迁移归档。下方为原始归档说明，Lean 源码未改写。

# 1+1.745928 — V7 Lean 源码归档

本目录保存原 V7 标签 `v7-verified-20261202` 中的全部 **4,622 个已跟踪 `.lean` 文件**，保留原相对目录结构。源码来自固定 Git 提交，不是从原仓库较早的当前工作区复制，也不混入后续 1+1.7433 版本。

## 来源与完整性

- 来源标签：`v7-verified-20261202`
- 来源提交：`39aa4e660a465a440a18691ade2408376520f5a4`
- 来源提交日期：2026-12-02 17:21:12 +08:00
- 本次归档日期：2026-12-07
- Lean 文件：**4,622 个，共 156,658,594 bytes**
- 每个源码文件均已与来源提交的 Git blob 哈希逐一比对。
- `SOURCE_MANIFEST.json` 记录全部归档源文件的路径、字节数、Git blob 哈希与 SHA-256。

原标签包含 `Goldbach1745928/`、`Goldbach174602/`、顶层 Lean 入口和 `notes/` 内的 Lean 文件；它们均按原样保留。另附来源提交中的 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` 和 `LICENSE`。本说明与校验清单是本次归档新增文件，不属于原证明源码。

未包含 `.lake/`、编译缓存、外部依赖源码、原仓库完整 Git 历史或其他版本的交付包。此目录是源码快照，不是预装依赖的离线构建包。

## 工具链与依赖

- Lean：`leanprover/lean4:v4.33.0-rc1`
- Mathlib：`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`
- goldbach-lean：`9d4c3a4010d42aedd9e7231bf94386019cfffccc`

其余依赖版本保存在原始 `lake-manifest.json` 中。复现时应在本目录内使用对应 Lean/Lake 工具链；本次上传没有重新运行构建或安装依赖。

## 证明范围与历史验收

主要入口为 `Goldbach1745928/V7/Main.lean` 中的 `Goldbach1745928.V7.v7_main`。该定理保留三组显式输入：

- `Spectral.KuznetsovHyp D`
- `Spectral.KimSarnakHyp D`
- `Spectral.ABLFactorizationHyp D`

**因此，完整保存这套源码，不表示上述三组假设已经在 Lean 中被无条件证明。**

保存的 2026-12-02 历史验收日志记录 `Build completed successfully (13816 jobs).`、`BUILD_EXIT=0`、`AUDIT_EXIT=0`，并将主定理所用公理列为 `[propext, Classical.choice, Quot.sound]`。标准公理输出不等于消除了定理参数中的显式假设。

2026-12-07 本次归档验证的是文件完整性与上传一致性，**不是一次新的 Lean 编译或数学审计**。

## 许可

原始许可文本保存在 `LICENSE`，归档未改写原源码中的版权或许可声明。
