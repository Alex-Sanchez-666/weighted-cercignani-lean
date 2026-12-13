# Weighted Cercignani inequalities in Lean 4

Formalization of *Weighted Cercignani inequalities and the cost of independent sampling in a hard-sphere gas* (GeWu SciLab). This snapshot covers only Zenodo v1, <https://doi.org/10.5281/zenodo.25115851>. Git tag `zenodo-v1` fixes this correspondence.

Lean and Mathlib v4.24.0. Run `python3 validate.py` for the archived evidence or `bash verify.sh` for a fresh build with Lake, Git and elan on Linux. The latter downloads dependencies and uses substantial disk space. The archived results come from the original isolated build. The theorem correspondence is a self-review.

## 版本记录

本次仅对应 Zenodo v1。源码包 MD5 为 `5b7510cd0d425c213ff00f67f028881a`，PDF MD5 为 `65f2735172fe4bf5c1eb5f5c28bba10e`。后续版本保留旧标签，逐项核对论文假设、量词、结论与定义的变化，更新证明和对照页，重新编译并审计后再打新标签。

## P23081 论文与 Lean 对照复核

2026-12-13 · 对照稿为 Weighted Cercignani inequalities and the cost of independent sampling in a hard-sphere gas。原稿 source.zip 的 SHA-256 为 `9f3262caf414b6b7064bcde37a49f3f007fd9af7623cfcf5b9c94fc77a1d98e0`。

**自查结果**　逐项检查五份正文中 15 个编号命题，未发现改变其结论的错配。每个链接都包括原始 TeX、解释、源码位置和 Lean 打印的类型与定义。原稿宏按原样保留。这里的自查针对命题、定义与适用范围，未将自然语言翻译本身当作机器证明，也未逐行翻译原文的每条推导、文献史或叙述。

| 序号 | 对照页 | 原稿 | 主要入口 |
|---|---|---|---|
| 1 | [main](docs/claims/01-main.md) | main.tex L94–113 | `sphereMain` |
| 2 | [range](docs/claims/02-range.md) | main.tex L154–166 | `paperCompatibility` |
| 3 | [algebra](docs/claims/03-algebra.md) | main.tex L191–202 | `physical` |
| 4 | [estimate](docs/claims/04-estimate.md) | main.tex L265–273 | `paperEstimate` |
| 5 | [criterion](docs/claims/05-criterion.md) | main.tex L317–328 | `paperVariation` |
| 6 | [powcor](docs/claims/06-powcor.md) | main.tex L334–336 | `paperPower` |
| 7 | [threshold](docs/claims/07-threshold.md) | sharp.tex L29–36 | `paperThreshold` |
| 8 | [classification](docs/claims/08-classification.md) | sharp.tex L113–118 | `paperClassification` |
| 9 | [cloud](docs/claims/09-cloud.md) | hard-spheres.tex L36–49 | `gasProfileExists` |
| 10 | [particles](docs/claims/10-particles.md) | hard-spheres.tex L93–99 | `CloudWindow.powerMSE` |
| 11 | [test](docs/claims/11-test.md) | hard-spheres.tex L120–126 | `movingSnapshotTesting` |
| 12 | [defect](docs/claims/12-defect.md) | information.tex L14–23 | `PaperCloud.paperDefect` |
| 13 | [twoscores](docs/claims/13-twoscores.md) | information.tex L62–68 | `PaperCloud.uniformTwoScores` |
| 14 | [best](docs/claims/14-best.md) | sampling.tex L13–25 | `PaperCloud.paperBest` |
| 15 | [ordinary](docs/claims/15-ordinary.md) | sampling.tex L105–111 | `PaperCloud.ordinaryLimit` |

## 本次补强

- **环带与变分**　约束基、目标向量和任意目标可达的量词都显式给出。把拓扑支撑、径向变分、球面积分和三维 Maxwell 测度连接起来。
- **双读数**　原先的 paperJoint 在给定极限路径后断言存在常数，证明实际选用固定常数。新增 uniformTwoScores 将常数的选择移到所有路径之前。
- **三种 KL**　两种制备之间的散度对任意非负时间守恒。与独立 Poisson 参照比较的 J 乘 δ²。最佳采样的 C 保留真实计数律并除以平均粒子数。三者在无标号配置上的公式已分别核对。原表仅列最优性判据时没有明确列出可达到性，现由 paperOptimizer 一并给出。
- **极限**　补入总信息的二阶主项与三阶余项、最佳采样增量的固定振幅极限、样本量变化时普通抽样的总变差极限。正文未编号的加权熵符号见 [WeightedSigns](proofs/WeightedSigns.lean)，逆幂势参数应用见 [InversePowers](proofs/InversePowers.lean)。

## 对应约定与边界

1. R3 采用三维欧氏空间。高斯常数的写法由 [logPrefactorEq](proofs/LogPrefactor.lean) 连接。碰撞耗散含 1/4，角核在有效区间外选可测延拓。硬球截面取 1/4，折叠半球后权重是 sin θ / 2。
2. 有限维约束通过向量和连续线性泛函编码。可测密度选取逐点非负的代表，几乎处处相同即对应同一个概率律。原文小量估计使用明确常数、区间或滤子极限。检测极限使用可数生成滤子，覆盖通常的序列极限。
3. 比较的是数学结论，证明路线可以不同。例如项目自行导出了碰撞相关函数界和谱界。没有为原文引述的外部研究结果添加公理。关于物理势产生何种截面的外部文献、猜想的历史诠释及优先权不属本次证明。
4. 本次为同一助手自查，未经独立审稿。731 个证明模块由原 720 个和新增 11 个组成。原 720 个的隔离编译有 39 条风格警告。新增 11 个在新目录中针对已校验的原构建重新编译，未报告警告。联合审计覆盖 5,237 个声明，包括自动生成项。它们并非 5,237 条论文结论。

## 文件与验证

- [proofs](proofs) 保留原 720 个模块及清单。[review](review) 保留 11 个复核模块，共新增 23 条手写定理。入口为 [ReviewUniform](review/ReviewUniform.lean)，同时导入原来的 Paper 与 PaperProjection。
- [正文指纹](docs/MANUSCRIPT.sha256) 和 [逐条索引](docs/claims.json) 固定原稿。各原文哈希覆盖 begin 到 end，采用 UTF-8、LF，无结尾换行。
- [联合审计记录](checks/ReviewAudit.log)、[审计源码](checks/ReviewAudit.lean) 与 [完整类型输出](checks/Statements.log) 放在 checks。审计白名单仅含 propext、Classical.choice、Quot.sound。
- 运行 `python3 validate.py` 校验文件、原文片段、源码链接及审计报告。该操作不编译 Lean。
- 从仓库根目录运行 `bash verify.sh` 可用 Lake 重新构建并运行审计。历史构建哈希用于追溯，不要求不同机器生成相同二进制文件。
