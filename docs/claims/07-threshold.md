# 7. threshold · sharp.tex L29–36

两种角核条件的量词逐项核对。Physical 同时测试常数、线性项和平方范数。上界失败者允许支撑半径变化。额外有限族在此只要求连续，覆盖文中的解析族。paperProjection 给出正交投影的唯一性以及用括号权表示的谱界，适用光滑紧支撑测试。

## 论文原文

```tex
\begin{theorem}\label{threshold}
Assume either~\eqref{fold} or~\eqref{cutoff}, and fix $0<m<1<L$. Consider the class of all densities $f=Mp$ sharing the mass, momentum, and energy of $M$ such that $m\leq p\leq L$ and $p-1\in C_c^\infty(\R^3)$, with no uniform restriction on the support radius of $p-1$. Then
\[
 \D_B(f)\geq c\,E_q(f)\quad\text{for some }c=c(B,m,L,q)>0
 \quad\Longleftrightarrow\quad q\leq\kappa .
\]
Moreover, this threshold is unchanged if one additionally imposes $\int_{\R^3}(f-M)a(|v|)\dd v=0$ for any prescribed finite collection of real-analytic profiles $a:(0,\infty)\to\R$ that are bounded near zero and of at most polynomial growth at infinity. Failure for every $q>\kappa$ already occurs within radial densities.
\end{theorem}
```

## 源码

- [paperThreshold](../../proofs/SharpPaper.lean#L16)
- [paperProfiles](../../proofs/SharpPaper.lean#L26)
- [paperRadialFailure](../../proofs/SharpPaper.lean#L37)
- [paperProjection](../../proofs/PaperProjection.lean#L8)

## Lean 输出

```lean
P23081.paperThreshold {K : Kernel} {q ν m L : ℝ} (hk : PaperRegime K ν) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) :
  (∃ c, 0 < c ∧ ∀ (p : R3 → ℝ), RatioClass m L p → Physical p → c * E q p ≤ sphereD K fun x => M x * p x) ↔ q ≤ K.γ + ν
P23081.paperProfiles {K : Kernel} {q ν m L : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {A : ℝ → V} (hk : PaperRegime K ν) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
  (hA : ContinuousOn A (Set.Ioi 0)) :
  (∃ c,
      0 < c ∧
        ∀ (p : R3 → ℝ),
          RatioClass m L p → Physical p → Matches (profiles A) p → c * E q p ≤ sphereD K fun x => M x * p x) ↔
    q ≤ K.γ + ν
P23081.paperRadialFailure {K : Kernel} {q ν m L : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {A : ℝ → V} (hk : PaperRegime K ν) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
  (hA : ContinuousOn A (Set.Ioi 0)) (hq : K.γ + ν < q) {c : ℝ} (hc : 0 < c) :
  ∃ p,
    RatioClass m L p ∧
      Physical p ∧
        Matches (profiles A) p ∧ (∀ (x y : R3), ‖x‖ = ‖y‖ → p x = p y) ∧ (sphereD K fun x => M x * p x) < c * E q p
P23081.paperProjection {K : Kernel} {ν : ℝ} (hk : PaperRegime K ν) :
  have k := K.γ + ν;
  ∃ c,
    0 < c ∧
      ∀ (g : R3 → ℝ),
        ContDiff ℝ (↑⊤) g →
          HasCompactSupport g →
            (∃! p, Projects g p) ∧
              ∀ (p : Coeff), Projects g p → c * ∫ (x : R3), M x * bracket x ^ k * (g x - mode p x) ^ 2 ≤ sphereQ K g
def P23081.PaperRegime : Kernel → ℝ → Prop :=
fun K ν => ν = 0 ∧ CutoffRegime K ∨ GrazingRegime K ν
def P23081.CutoffRegime : Kernel → Prop :=
fun K =>
  K.γ ≤ 1 ∧
    MeasureTheory.IntegrableOn (folded K.b) (Set.Ioc 0 (Real.pi / 2)) MeasureTheory.volume ∧
      ∃ b, 0 < b ∧ ∀ (x y : R3), ‖x‖ = 1 → ‖y‖ = 1 → b ≤ ∫ (z : R3), angularMinimum K x y z ∂surface
structure P23081.GrazingRegime (K : Kernel) (ν : ℝ) : Prop
number of parameters: 2
fields:
  P23081.GrazingRegime.positive : 0 < ν
  P23081.GrazingRegime.belowTwo : ν < 2
  P23081.GrazingRegime.lower : ∃ c, 0 < c ∧ ∀ t ∈ Set.Ioc 0 (Real.pi / 2), c * t ^ (-1 - ν) ≤ folded K.b t
  P23081.GrazingRegime.upper : ∃ C, 0 < C ∧ ∀ t ∈ Set.Ioc 0 (Real.pi / 2), folded K.b t ≤ C * t ^ (-1 - ν)
constructor:
  P23081.GrazingRegime.mk {K : Kernel} {ν : ℝ} (positive : 0 < ν) (belowTwo : ν < 2)
    (lower : ∃ c, 0 < c ∧ ∀ t ∈ Set.Ioc 0 (Real.pi / 2), c * t ^ (-1 - ν) ≤ folded K.b t)
    (upper : ∃ C, 0 < C ∧ ∀ t ∈ Set.Ioc 0 (Real.pi / 2), folded K.b t ≤ C * t ^ (-1 - ν)) : GrazingRegime K ν
structure P23081.RatioClass (m L : ℝ) (p : R3 → ℝ) : Prop
number of parameters: 3
fields:
  P23081.RatioClass.lower : 0 < m
  P23081.RatioClass.low : m < 1
  P23081.RatioClass.high : 1 < L
  P23081.RatioClass.bounds : ∀ (x : R3), p x ∈ Set.Icc m L
  P23081.RatioClass.smooth : ContDiff ℝ (↑⊤) p
  P23081.RatioClass.compact : HasCompactSupport fun x => p x - 1
constructor:
  P23081.RatioClass.mk {m L : ℝ} {p : R3 → ℝ} (lower : 0 < m) (low : m < 1) (high : 1 < L)
    (bounds : ∀ (x : R3), p x ∈ Set.Icc m L) (smooth : ContDiff ℝ (↑⊤) p)
    (compact : HasCompactSupport fun x => p x - 1) : RatioClass m L p
def P23081.Physical : (R3 → ℝ) → Prop :=
fun p => ∀ (a : Coeff), ∫ (x : R3), M x * (p x - 1) * mode a x = 0
def P23081.Projects : (R3 → ℝ) → Coeff → Prop :=
fun u a => ∀ (b : Coeff), ∫ (x : R3), M x * (u x - mode a x) * mode b x = 0
def P23081.E : ℝ → (R3 → ℝ) → ℝ :=
fun q p => ∫ (x : R3), M x * speed x ^ q * Phi (p x)
def P23081.Phi : ℝ → ℝ :=
fun t => t * Real.log t - t + 1
```
