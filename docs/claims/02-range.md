# 2. range · main.tex L154–166

用 U 中的向量 S 列出约束基，V 中的 A 列出目标。z(A r)=l(S r) 正是目标组合落入约束空间。Realizes 把约束坐标指定为 0，目标坐标指定为 y。闭支撑、三维体积积分和所有 y 的等价条件均已补证。μR 在负半轴的延拓不影响支撑在正环带的测试。

## 论文原文

```tex
\begin{proposition}\label{range}
Let $I=(a,b)$ with $0<a<b<\infty$, and let $S$ be a finite-dimensional
space of smooth real functions on a neighborhood of $\overline I$.
Let $a_1,\ldots,a_m$ be smooth there as well. A vector $y\in\R^m$ can be
realized as $(\M_{a_j}(h))_{j=1}^m$ by a smooth radial $h$ supported
in $\overline I$ with $\M_s(h)=0$ for every $s\in S$ if and only if
\begin{equation}\label{compat}
 \sum_{j=1}^m z_ja_j\in S\ \text{on }I
 \quad\Longrightarrow\quad z\cdot y=0 .
\end{equation}
In particular, every $y\in\R^m$ is attainable if and only if $a_1,\ldots,a_m$ are linearly
independent modulo $S$ on $I$.
\end{proposition}
```

## 源码

- [paperCompatibility](../../review/ReviewRange.lean#L15)
- [paperAllTargets](../../review/ReviewRange.lean#L35)
- [paperRange](../../review/ReviewRadial.lean#L32)
- [closedShell](../../review/ReviewRadial.lean#L8)

## Lean 输出

```lean
P23081.paperCompatibility {a b : ℝ} {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (ha : 0 < a)
  (hab : a < b) {S : ℝ → U} {A : ℝ → V} (hS : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ (↑⊤) S r)
  (hA : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ (↑⊤) A r) (y : V) :
  Realizes a b S A y ↔ ∀ (z : V →L[ℝ] ℝ), (∃ l, ∀ r ∈ Set.Ioo a b, z (A r) = l (S r)) → z y = 0
P23081.paperAllTargets {a b : ℝ} {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (ha : 0 < a)
  (hab : a < b) {S : ℝ → U} {A : ℝ → V} (hS : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ (↑⊤) S r)
  (hA : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ (↑⊤) A r) :
  (∀ (y : V), Realizes a b S A y) ↔ ∀ (z : V →L[ℝ] ℝ), (∃ l, ∀ r ∈ Set.Ioo a b, z (A r) = l (S r)) → z = 0
P23081.paperRange {a b : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] (ha : 0 < a) (hab : a < b) (v : ℝ → V) (hv : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ (↑⊤) v r) (y : V) :
  (∃ g,
      ContDiff ℝ (↑⊤) g ∧
        tsupport g ⊆ Set.Icc a b ∧
          (ContDiff ℝ ↑⊤ fun x => g ‖x‖) ∧
            MeasureTheory.Integrable (fun r => g r • v r) μR ∧ ∫ (x : R3), (M x * g ‖x‖) • v ‖x‖ = y) ↔
    ∀ (m : V →L[ℝ] ℝ), (∀ r ∈ Set.Ioo a b, m (v r) = 0) → m y = 0
P23081.closedShell {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
  tsupport g ⊆ Set.Icc a b ↔ Function.support g ⊆ Set.Ioo a b
def P23081.Realizes : {U V : Type} →
  [inst : NormedAddCommGroup U] →
    [NormedSpace ℝ U] → [inst : NormedAddCommGroup V] → [NormedSpace ℝ V] → ℝ → ℝ → (ℝ → U) → (ℝ → V) → V → Prop :=
fun {U V} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] a b S A y =>
  ∃ g,
    ContDiff ℝ (↑⊤) g ∧
      tsupport g ⊆ Set.Icc a b ∧
        (ContDiff ℝ ↑⊤ fun x => g ‖x‖) ∧
          MeasureTheory.Integrable (fun r => g r • (S r, A r)) μR ∧ ∫ (x : R3), (M x * g ‖x‖) • (S ‖x‖, A ‖x‖) = (0, y)
```
