# 4. estimate · main.tex L265–273

有限角矩允许零值。上界以逐点梯度上界 L 和逐点 |εh|≤1/2 表述，取一致范数即原文。使用球面积分、实际的 9/4 常数和三阶余项。严格正性同时需要正角矩及非零 h。

## 论文原文

```tex
\begin{lemma}\label{estimate}
Suppose $B(u,\sigma)=|u|^\gamma b(\theta)$ with $\gamma>-3$, $b\geq 0$ measurable, and $J_b<\infty$ in~\eqref{Jb}. If $h\in C_c^\infty(\R^3)$ with $H=\|h\|_\infty$ and $L=\|\nabla h\|_\infty$, then for $|\eps|H\leq 1/2$,
\begin{equation}\label{bound}
 0\leq\D_B(M(1+\eps h))
 \leq\frac94\eps^2 L^2 J_b
      \iint_{\R^3\times\R^3} MM_*|u|^{\gamma+2}\dd v\dd v_* < \infty ,
\end{equation}
and $\D_B(M(1+\eps h))=\eps^2Q_B(h)+O(|\eps|^3)$. Moreover, if $J_b>0$ and $h$ is not identically zero, then $0<Q_B(h)<\infty$.
\end{lemma}
```

## 源码

- [paperEstimate](../../proofs/PaperEstimate.lean#L8)
- [strictSphereQ](../../proofs/NonradialStrict.lean#L38)
- [sphereDEq](../../proofs/SphereForms.lean#L7)
- [sphereQEq](../../proofs/SphereForms.lean#L22)

## Lean 输出

```lean
P23081.paperEstimate {h : R3 → ℝ} {b : ℝ → ℝ} (hb : FiniteAngular b) {γ : ℝ} (hg : -3 < γ) (hs : ContDiff ℝ (↑⊤) h)
  (hc : HasCompactSupport h) {L : NNReal} (hl : ∀ (x : R3), ‖fderiv ℝ h x‖₊ ≤ L) :
  (∀ (e : ℝ),
      (∀ (x : R3), |e * h x| ≤ 1 / 2) →
        (allD γ b fun x => M x * perturb h e x) ∈
          Set.Icc 0 (9 / 4 * e ^ 2 * ↑L ^ 2 * angularMoment b * relativeMoment γ)) ∧
    (∃ C, 0 ≤ C ∧ ∀ᶠ (e : ℝ) in nhds 0, |(allD γ b fun x => M x * perturb h e x) - e ^ 2 * allQ γ b h| ≤ C * |e| ^ 3) ∧
      (0 < angularMoment b → h ≠ 0 → 0 < allQ γ b h)
P23081.strictSphereQ (K : Kernel) {g : R3 → ℝ} (hs : ContDiff ℝ (↑⊤) g) (hc : HasCompactSupport g) (hn : g ≠ 0) :
  0 < sphereQ K g
P23081.sphereDEq {g : R3 → ℝ} (K : Kernel) (hg : Measurable g) : sphereD K g = D K g
P23081.sphereQEq {g : R3 → ℝ} (K : Kernel) (hg : Measurable g) : sphereQ K g = quadraticForm K g
structure P23081.FiniteAngular (b : ℝ → ℝ) : Prop
number of parameters: 1
fields:
  P23081.FiniteAngular.meas : Measurable b
  P23081.FiniteAngular.pos : ∀ t ∈ Set.Ioc 0 Real.pi, 0 ≤ b t
  P23081.FiniteAngular.angular : MeasureTheory.IntegrableOn (fun t => t ^ 2 * folded b t) (Set.Ioc 0 (Real.pi / 2))
      MeasureTheory.volume
constructor:
  P23081.FiniteAngular.mk {b : ℝ → ℝ} (meas : Measurable b) (pos : ∀ t ∈ Set.Ioc 0 Real.pi, 0 ≤ b t)
    (angular :
      MeasureTheory.IntegrableOn (fun t => t ^ 2 * folded b t) (Set.Ioc 0 (Real.pi / 2)) MeasureTheory.volume) :
    FiniteAngular b
def P23081.angularMoment : (ℝ → ℝ) → ℝ :=
fun b => 2 * Real.pi * ∫ (t : ℝ) in Set.Ioc 0 (Real.pi / 2), t ^ 2 * folded b t
def P23081.relativeMoment : ℝ → ℝ :=
fun γ => ∫ (z : R3 × R3), M z.1 * M z.2 * ‖z.1 - z.2‖ ^ (γ + 2) ∂MeasureTheory.volume.prod MeasureTheory.volume
def P23081.allD : ℝ → (ℝ → ℝ) → (R3 → ℝ) → ℝ :=
fun γ b g =>
  ∫ (z : SpherePhase),
    fullAngular b (fun p => ‖p.1.1 - p.1.2‖ ^ γ * diss (g p.1.1 * g p.1.2) (g (afterPlus p) * g (afterMinus p)))
      z ∂sphereBase
def P23081.allQ : ℝ → (ℝ → ℝ) → (R3 → ℝ) → ℝ :=
fun γ b g =>
  ∫ (z : SpherePhase),
    fullAngular b
      (fun p =>
        M p.1.1 * M p.1.2 * ‖p.1.1 - p.1.2‖ ^ γ * ((g (afterPlus p) + g (afterMinus p) - g p.1.1 - g p.1.2) ^ 2 / 4))
      z ∂sphereBase
```
