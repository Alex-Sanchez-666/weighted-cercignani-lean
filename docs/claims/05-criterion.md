# 5. criterion · main.tex L317–328

适用光滑正径向权。前三个坐标是质量、能量及加权能量。paperVariation 把导数写成三维泛函的导数。paperFailure 直接用球面耗散，反例保留向量动量。可积性在有界环带上由光滑性保证，Lean 的 admissible 将它显式列出。

## 论文原文

```tex
\begin{proposition}\label{criterion}
On a fixed open annulus $I=(a,b)$ with $0<a<b<\infty$, the first variation
of $\mathcal{F}_w$ at $M$ vanishes along every smooth radial perturbation supported in
$[a,b]$ preserving the moments $1,r^2,r^2w$ if and only if there exist real constants
$\alpha,\beta,\delta$ such that
\begin{equation}\label{rational}
 (1-\delta r^2)w(r)=\alpha+\beta r^2\qquad(a<r<b).
\end{equation}
Whenever~\eqref{rational} fails on $I$, every kernel satisfying Lemma~\ref{estimate} with $J_b>0$
admits a family $f_\eps=M(1+\eps h)$ ($\operatorname{supp}h\subset[a,b]$) preserving mass, momentum, energy, and the $w$-weighted energy such that
$\mathcal{F}_w(f_\eps)\geq\eps$ and $\D_B(f_\eps)/\mathcal{F}_w(f_\eps)\to 0$ as $\eps\downarrow 0$.
\end{proposition}
```

## 源码

- [paperVariation](../../review/ReviewVariation.lean#L7)
- [paperFailure](../../review/ReviewVariation.lean#L35)

## Lean 输出

```lean
P23081.paperVariation {a b : ℝ} {w : ℝ → ℝ} (ha : 0 < a) (hab : a < b) (hw : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ (↑⊤) w r)
  (hp : ∀ r ∈ Set.Ioo a b, 0 < w r) :
  (∀ (g : ℝ → ℝ),
      ContDiff ℝ (↑⊤) g →
        tsupport g ⊆ Set.Icc a b →
          MeasureTheory.Integrable (fun r => g r • tests w r) μR →
            (∀ i ∈ {0, 1, 2}, (∫ (x : R3), (M x * g ‖x‖) • tests w ‖x‖) i = 0) → HasDerivAt (weighted3 w g) 0 0) ↔
    RationalOn w a b
P23081.paperFailure {a b : ℝ} {w : ℝ → ℝ} (ha : 0 < a) (hab : a < b) (hw : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ (↑⊤) w r)
  (hp : ∀ r ∈ Set.Ioo a b, 0 < w r) (hr : ¬RationalOn w a b) :
  ∃ g,
    ContDiff ℝ (↑⊤) (liftG (translate g)) ∧
      Function.support (liftG (translate g)) ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b} ∧
        (∀ (e : ℝ),
            ∫ (u : R3), (density (translate g) e u - M u) • tests w ‖u‖ = e • vec 0 0 0 0 1 0 ∧
              ∫ (u : R3), (density (translate g) e u - M u) • u = 0) ∧
          (∀ᶠ (e : ℝ) in nhdsWithin 0 (Set.Ioi 0), e ≤ weighted3 w g e) ∧
            ∀ (K : Kernel),
              Filter.Tendsto (fun e => sphereD K (density (translate g) e) / weighted3 w g e) (nhdsWithin 0 (Set.Ioi 0))
                (nhds 0)
def P23081.RationalOn : (ℝ → ℝ) → ℝ → ℝ → Prop :=
fun w a b => ∃ α β δ, ∀ r ∈ Set.Ioo a b, (1 - δ * r ^ 2) * w r = α + β * r ^ 2
def P23081.tests : (ℝ → ℝ) → ℝ → Six :=
fun w r => vec 1 (r ^ 2) (r ^ 2 * w r) 0 (w r) 0
def P23081.weighted3 : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ :=
fun w g e => ∫ (u : R3), w ‖u‖ * density (translate g) e u * Real.log (density (translate g) e u / M u)
```
