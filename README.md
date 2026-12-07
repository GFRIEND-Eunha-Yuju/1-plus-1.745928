# 1+1.745928：陈氏定理的相对因子界

本仓库保存论文 **The (1 + 1.745928) Bound in Goldbach's Problem via a Quadratic Refinement of Chen's Weight** 对应的 V7 Lean 4 源码。作者为 Jianzhao Wang、Taoyu Zhu 和 Xidan Song。论文献给陈氏定理六十周年。

- 论文：[arXiv:2612.04863v1](https://arxiv.org/abs/2612.04863v1)，2026 年 12 月 3 日提交。
- 数值证书与计算程序：[Zenodo 24676274](https://doi.org/10.5281/zenodo.24676274)。
- 上游形式化项目：[WestriverOfJLU/goldbach-1745928](https://github.com/WestriverOfJLU/goldbach-1745928)。

## 研究问题与主要结果

陈氏定理说明，每个充分大的偶数均可写成一个素数与一个至多含两个素因子的整数之和，素因子按重数计算。本文沿用 Li–Liu 的相对因子表述：将表示写成

$$
N=p+rq,\qquad p,q\text{ 为素数},\qquad r=1\text{ 或 }r\text{ 为素数},
$$

并要求 $r\le q^{a-1}$。“$1+a$”中的 $a$ 描述两个因子的相对大小。本文将这一界从 $a=1.9$ 推进至 $a=1.745928$，即

$$
r\le q^{0.745928}.
$$

论文定理 1.1 同时给出两类表示的计数下界。记 $D_{1,2}(N)$ 为满足 $N-p\ge2$ 且 $\Omega(N-p)\le2$ 的素数 $p<N$ 的个数；$D_b(N)$ 为其中满足上述相对因子条件的素数 $p$ 的个数，其中 $b=93241/125000=0.745928$。采用归一化

$$
H_N=C(N)\frac{N}{(\log N)^2},\qquad
C(N)=\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right)
\prod_{\substack{\ell\mid N\\\ell>2}}\frac{\ell-1}{\ell-2},
$$

两处乘积均遍历素数，论文得到

$$
\liminf_{\substack{N\to\infty\\2\mid N}}\frac{D_{1,2}(N)}{H_N}>1.98819,
\qquad
\liminf_{\substack{N\to\infty\\2\mid N}}\frac{D_b(N)}{H_N}>\frac1{400000}.
$$

因此结论适用于**充分大的偶数**；本文没有给出适用于全部偶数的有限阈值验证，也没有证明二元哥德巴赫猜想。

## 证明思路

证明将带权筛的正贡献与两项损失分开估计，再归结为具有严格正余量的有理数比较。

1. **把分布估计转移到带标记的筛计数（第 3 节）。** 以 Lichtman 的分布与模数分解结果为输入，用“首次被排除的前缀”恒等式控制 Rosser 权重投影后的密度。将模数系数按带标签的区间盒实现为三重卷积，并处理边界条带、小素数恢复及低秩情形，使后续所需的单边筛估计满足相应的分解和支撑条件。

2. **用四标记 Buchstab 展开改进乘积上界（第 4 节）。** 先建立素数乘积的补数仍为素数时的统一上界，再在三标记项中作一次 Buchstab 展开。选取可提高筛水平的四维区间盒，得到额外节省 $G_4$，把上界系数压到 $K=6.78273257$。同一个上界用于控制高秩修正和不满足相对因子条件的半素数。

3. **在陈氏权重中加入二次项（第 5 节）。** 令 $v_2$ 统计 $N-p$ 中对数指数落在 $[31/200,25/128)$ 的素因子数，向权重加入 $\binom{v_2}{2}$。这一项计入该区间内的无序素因子对，增加带标记筛和的正贡献；它对三个及以上素因子的余数产生的代价也计入修正。将各项按符号分别作下界或上界估计，得到归一化的带符号贡献 $L>5.20025515$。

4. **计算修正的几何质量（第 6 节）。** 按五个素因子指数区间的占用数分类，把高秩修正写成有限个单纯形积分，得到质量 $J<0.473563690$，相应损失至多为 $KJ$。不满足 $r\le q^b$ 的半素数具有几何质量 $\log(1/b)$，其损失至多为 $K\log(1/b)$。

5. **用定向数值界完成比较（第 7–8 节）。** 筛函数和积分采用向外舍入的有理数界；高秩修正通过区间倒数权重的卷积与 Eulerian 数给出的网格切片体积计算。最终验证

   $$
   L-KJ>1.98819,\qquad
   L-K\bigl(J+\log(1/b)\bigr)>\frac1{400000}.
   $$

   第二个严格正下界给出所需的相对因子表示。这里使用的是覆盖积分区域并控制误差的数值证书，而非浮点近似值的直接比较。

## Lean 形式化

主要入口为 [`Goldbach1745928/V7/Main.lean`](Goldbach1745928/V7/Main.lean) 中的 `Goldbach1745928.V7.v7_main`。证明链依次连接谱论分布输入、Lichtman 模数分解、带标记筛的转移、四标记上界、带符号权重及修正计数。

| 内容 | 源码入口 |
| --- | --- |
| 谱论输入与分布估计 | [`V7/Spectral.lean`](Goldbach1745928/V7/Spectral.lean) |
| 模数分解与分布命题 | [`V7/Lichtman.lean`](Goldbach1745928/V7/Lichtman.lean) |
| 带标记筛转移 | [`V7/Transfer.lean`](Goldbach1745928/V7/Transfer.lean) |
| 四标记乘积上界 | [`V7/Upper.lean`](Goldbach1745928/V7/Upper.lean) |
| 带符号筛权重 | [`V7/Weight.lean`](Goldbach1745928/V7/Weight.lean) |
| 高秩修正与排除半素数 | [`V7/Correction.lean`](Goldbach1745928/V7/Correction.lean) |

**本快照的形式化范围。** `v7_main` 仍以 `Spectral.KuznetsovHyp D`、`Spectral.KimSarnakHyp D` 和 `Spectral.ABLFactorizationHyp D` 为显式输入，分别承载迹公式、谱界和 Assing–Blomer–Li 相关结果。代码证明的是在这些输入下推出 `RefinedAnalyticBounds refinedExponent`，继而得到表示结论；这三组输入本身未在该入口中消除。论文的数学论证与本快照的 Lean 依赖范围应分别阅读。

保存的 2026 年 12 月 2 日历史验收记录为 `Build completed successfully (13816 jobs).`、`BUILD_EXIT=0`、`AUDIT_EXIT=0`，主定理的公理输出为 `[propext, Classical.choice, Quot.sound]`。公理审计与定理参数检查是两件事：标准公理列表不意味着显式假设已被证明。2026 年 12 月 7 日的仓库整理只核对源码及发布完整性，未重新运行完整 Lean 构建。

## 版本与复现

### 固定源码与工具链

| 项目 | 版本或提交 |
| --- | --- |
| 论文 | `arXiv:2612.04863v1` |
| 源码来源标签 | `v7-verified-20261202` |
| 源码来源提交 | `39aa4e660a465a440a18691ade2408376520f5a4` |
| 来源提交时间 | `2026-12-02 17:21:12 +08:00` |
| Lean / Lake 工具链 | `leanprover/lean4:v4.33.0-rc1` |
| Mathlib | `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| goldbach-lean | `9d4c3a4010d42aedd9e7231bf94386019cfffccc` |

其余依赖锁定在 [`lake-manifest.json`](lake-manifest.json)。源码包含 **4,622 个 Lean 文件，共 156,658,594 字节**；[`SOURCE_MANIFEST.json`](SOURCE_MANIFEST.json) 记录各文件路径、大小、Git blob 与 SHA-256。`Goldbach174602/`、`notes/` 和顶层入口均来自同一来源提交，为保存完整源码而保留。本快照不混入后续 `1+1.7433` 版本。

### Lean 构建

安装 `elan`，并在可访问依赖仓库的环境中执行：

```bash
git clone https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.745928.git
cd 1-plus-1.745928

elan toolchain install leanprover/lean4:v4.33.0-rc1
lake env lean --version
lake build Goldbach1745928
lake env lean Goldbach1745928/V7/Main.lean
```

请保留仓库中的 `lean-toolchain`、`lakefile.toml` 与 `lake-manifest.json`，不要将依赖更新到最新提交。复现记录应注明本仓库的 `git rev-parse HEAD`、工具链版本及构建日志。本仓库提供源码快照，不附带 `.lake/`、编译缓存或依赖源码，首次构建需要下载依赖。

### 论文数值证书

数值程序单独保存在上述 Zenodo 附件中，未包含在本 Lean 源码快照内。论文第 7 节将该组数值界标为 **V8**，本仓库来源标签则为 **V7**，两者版本名称不要混用。论文给出的再生与核验命令是在附件解压目录中执行：

```bash
cd supplement
bash run_all.sh
python verify_refined.py
```

该流程使用 Python 3 与 NumPy；`run_all.sh` 同时运行 V6 对照计算，`verify_refined.py` 检查本文的定向端点、两项计数下界及截断指数区间。也可在附件自带的计算记录上单独运行该核验器。具体网格与算术设置见论文第 7 节表 2 及附件说明；本次 README 整理未重新运行这一流程。

## 项目说明

`1-plus-1.745928` 是本项目的统一入口，合并保留原 `1-plus-1.7` 的发布历史；`1-plus-2` 作为另一项目独立保留。

感谢 Goldbach Open Conjecture Platform、知乎 AI4S 社群及各位贡献者。论文披露了语言模型在部分论证检查、数值证书复现和 Lean 形式化中的辅助使用；数学思路、证明策略与结果责任归于作者。

原始许可文本见 [`LICENSE`](LICENSE)，源码中的版权与许可声明保持不变。
