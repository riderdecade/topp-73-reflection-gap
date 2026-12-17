# 禁止反射会造成正面积损失

[English](README.md) · [论文](paper/paper.pdf) · [Lean 对照定理](ReflectionGap/Comparison.lean#L56) · [证明导读](docs/proof-overview.md)

**两块全等的多边形拼块，内部各自连通且互不相交。如果只能平移、旋转，不能翻面，能否把三角形铺得任意接近全满？** 对下面这族等腰三角形，答案是 **不能**。允许翻面时，沿对称轴切一刀就能精确铺满。禁止翻面后，无论拼块的形状多复杂，未覆盖部分的总面积仍有正下界。

这是 R. Nandakumar 在 [TOPP 第 73 题的相关问题第 3 项](https://topp.openproblem.net/p73)和[原文第 4 页 §2(10)](https://arxiv.org/pdf/1002.0122v3#page=4)提出的定性问题。本仓库的贡献是证明 **对同一个三角形，禁止反射会使未覆盖面积从可取零变成具有统一正下界**。

![高度为 2 的同一个三角形。左图的镜像拼块精确铺满，右图的平移示例留下阴影区域。](docs/two-placements.svg)

图中高度为 2。左图精确覆盖。右图只展示一种平移方案，斜线区域表示空隙，不代表最优解。即使每次都换一种符合条件的拼块和摆法，只靠平移和旋转也无法让空隙总面积趋于零。

## 定理

固定 $`h>\sqrt{3}`$，取顶点为 $`(-1,0)`$、$`(1,0)`$ 和 $`(0,h)`$ 的等腰三角形。

```math
P_h = \{(x,y) \in \mathbb{R}^2 : 0 \le y,\ h\lvert x\rvert + y \le h\}.
```

- **允许反射。** 沿竖直对称轴切开，得到两个互为镜像的闭凸三角形。它们的并集恰好是原三角形，交集是一条面积为零的线段。这个构造对所有正高度都成立。
- **只允许平移和旋转。** 存在 $`\varepsilon_h>0`$，对任意非空连通开集 $`U`$ 和任意保向欧氏等距映射 $`g`$，只要 $`U,gU\subseteq P_h`$ 且 $`U\cap gU=\varnothing`$，就有

```math
\mathrm{area}(U\cup gU)+\varepsilon_h \le \mathrm{area}(P_h).
```

下界只依赖于高度。对于 **内部连通、边界面积为零** 的拼块，只要求两块的内部不交，可以共用边界。这涵盖了内部连通的多边形拼块。开集版本对边界没有正则性要求。

## 已有成果与本仓库的贡献

Alexey Kravatskiy 于 2026 年 12 月 16 日（UTC）在 [SLOP 项目](https://mathnotslop.github.io/)公开了两份相关解答，两稿均注明由 OpenAI Dot 协助。下表的编号来自 [Nandakumar 原文](https://arxiv.org/pdf/1002.0122v3)。

| 问题 | 结果与归属 |
| --- | --- |
| §2(5) 平面的近满覆盖 | [Kravatskiy 的平面证明](https://github.com/alexlegeartis/MathNotSlop/blob/a1f1e76b22d87c1af0296d921d9e1a5e8791b2d5/results/geometry/nandakumar-near-perfect-connected-partitions/solution.md#L18-L53)表明，对任意 **不等边三角形**，即使允许反射，两个互不相交的全等连通开集仍有正面积损失。允许拼块不连通时，任意有界多边形和任意指定块数都可以做到任意接近铺满。 |
| §2(6) 高维的近满覆盖 | [Kravatskiy 的高维证明](https://github.com/alexlegeartis/MathNotSlop/blob/7da43fbf7cedee208d5f90eacf41fd4690c6dd64/results/geometry/nandakumar-near-perfect-connected-d3/solution.md#L16-L47)解决了逼近分支。在三维及以上的任意非空有界连通开区域中，可以用一个内部连通拼块的任意给定数量的平移副本，把剩余体积做得任意小。这里不要求精确铺满。 |
| §2(10) 限制全等变换 | **本仓库** 研究允许反射就能精确铺满的等腰三角形族。禁止反射后，所有满足上述条件的两块拼法都有统一的正面积损失。 |

沿对称轴切开的构造是已知事实。等腰三角形的两个底角相等，不等边三角形的论证在这里无法直接排除旋转。证明的关键是检查底角附近的点经过旋转后能否同时落进目标顶角或另一个底角，进而排除余下的旋转情形。详见[早期精确二分工作、共用方法与参考文献](docs/problem.md)。

本结果限于上述三角形族和两块拼法。它没有计算最优下界，也没有对所有多边形或所有高度作出分类。

## Lean 4 形式化

四个定理都位于 `Topp73Reflections` 命名空间。

| 内容 | Lean 定理 |
| --- | --- |
| 连通开集拼法的未覆盖面积下界 | [`topp73_reflections_positive_gap`](ReflectionGap/Topp73PhFinal.lean#L96) |
| 允许共用边界的拼块版本 | [`topp73_reflections_positive_gap_tile`](ReflectionGap/Topp73PhFinal.lean#L109) |
| 镜像精确覆盖 | [`topp73_reflection_exact_cover`](ReflectionGap/Topp73PhFinal.lean#L163) |
| 相同拼块条件下两种运动规则的对照 | [`topp73_reflection_separation`](ReflectionGap/Comparison.lean#L56) |

安装 Git、[Elan](https://github.com/leanprover/elan) 和 Python 3 后，在仓库根目录执行

```sh
python scripts/verify.py --cache
```

部分系统需要使用 `python3`。脚本会下载 Mathlib 构建缓存，运行 `lake build`，核对四个定理的陈述和公理，再从空环境开始让 Lean 内核重新检查这些证明及其依赖。已有缓存时可省略 `--cache`。另见[验证步骤](docs/verification.md)和[依赖来源](docs/provenance.md)。

## 引用与许可

引用软件可使用 [CITATION.cff](CITATION.cff)。请另行注明原题与所引用的已有证明。欢迎按[贡献指南](CONTRIBUTING.md)提交改进。

代码和仓库文档采用 [Apache-2.0](LICENSE)，[论文及 LaTeX 源码](paper/PAPER_LICENSE.md)采用 CC BY 4.0。第三方文件保留原许可和署名。
