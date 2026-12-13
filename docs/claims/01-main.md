# 1. main · main.tex L94–113

同一个径向 g 同时用于两项，先取 g 再对任意核成立。κ=3 的系数为 (1,3)。只固定物理矩时包括 κ=1。加权能量也固定时，κ=1 用相反符号，κ=0,2 只断言非恒定权失败。支撑条件给出半径 2 以外原样的高斯尾。Schwartz 收敛另见 SphereWitness.schwartz。

## 论文原文

```tex
\begin{theorem}\label{main}
Let $B(u,\sigma)=|u|^\gamma b(\theta)$ satisfy $\gamma>-3$ and \eqref{Jb}. Given $\kappa\in\R$, set $q_3=\kappa-2$ and $q_4=\kappa$ (corresponding to $\eta=2$ in Conjecture~4).
\begin{enumerate}
\item \emph{(Simultaneous failure with both weighted energies fixed).} For every $\kappa\in\R\setminus\{0,1,2\}$, there exists a single radial function $h\in C_c^\infty(\R^3)$ supported in $\{1\leq |v|\leq 2\}$ such that, for all sufficiently small $\eps>0$, the density $f_\eps=M(1+\eps h)$ satisfies
\begin{align}
 &\tfrac12 M\leq f_\eps\leq\tfrac32 M,\qquad
 \int_{\R^3}(f_\eps-M)(1,v,|v|^2)\dd v=0, \label{physical}\\
 &\int_{\R^3}(f_\eps-M)|v|^2 w_q(|v|)\dd v=0
                 \quad(q=q_3,q_4), \label{extra}
\end{align}
together with the simultaneous expansions
\begin{equation}\label{asym}
 \W_{q_3}(f_\eps)=c_3\eps+O(\eps^2),\qquad
 \W_{q_4}(f_\eps)=c_4\eps+O(\eps^2),\qquad
 \D_B(f_\eps)=\eps^2 Q_B(h)+O(\eps^3),
\end{equation}
where $c_3=c_4=1$ for $\kappa\neq 3$, $(c_3,c_4)=(1,3)$ for $\kappa=3$, and $0<Q_B(h)<\infty$. In particular, $\W_q(f_\eps)\geq\eps$ and $\D_B(f_\eps)/\W_q(f_\eps)\to 0$ as $\eps\downarrow 0$ simultaneously for $q=q_3$ and $q=q_4$.
\item \emph{(The exceptional integer exponents $\kappa\in\{0,1,2\}$).} Under the physical constraints~\eqref{physical} alone, a single radial $h\in C_c^\infty(\R^3)$ supported on $1\leq |v|\leq2$ yields~\eqref{asym} with $c_3=c_4=1$ whenever $\kappa\notin\{0,2\}$ (including hard spheres at $\kappa=1$). \par When~\eqref{extra} is also imposed at $\kappa=1$, the algebraic identity $r^2 w_{-1}=w_1+w_{-1}-2$ forces $\W_1(f_\eps)+\W_{-1}(f_\eps)=O(\eps^2)$, while a single radial $h$ still achieves $(c_3,c_4)=(-1,1)$ so that $f_{+\eps}$ refutes \eqref{target} for $q_4=1$ and $f_{-\eps}$ refutes \eqref{target} for $q_3=-1$. \par At $\kappa=0$ ($p=3$ for inverse powers) and $\kappa=2$, one weight reduces to $w_0\equiv 1$, while the remaining nonzero exponent ($q_3=-2$ or $q_4=2$) still fails with its weighted energy fixed.
\end{enumerate}
\end{theorem}
```

## 源码

- [sphereMain](../../proofs/SphereMain.lean#L34)
- [spherePhysical](../../proofs/SphereMain.lean#L56)
- [sphereExceptional](../../proofs/SphereMain.lean#L63)
- [forcedOne](../../proofs/ForcedMoments.lean#L24)
- [forcedThree](../../proofs/ForcedMoments.lean#L45)
- [exceptionalCancellation](../../proofs/ForcedEntropy.lean#L43)
- [SphereWitness.schwartz](../../proofs/SchwartzFamily.lean#L43)

## Lean 输出

```lean
P23081.sphereMain (k : ℝ) (h₀ : k ≠ 0) (h₁ : k ≠ 1) (h₂ : k ≠ 2) :
  ∃ g, SphereWitness k 1 (if k = 3 then 3 else 1) g ∧ BothEnergies k g ∧ SphereFailure g (k - 2) 1 ∧ SphereFailure g k 1
P23081.spherePhysical (k : ℝ) (h₀ : k ≠ 0) (h₂ : k ≠ 2) :
  ∃ g, SphereWitness k 1 1 g ∧ SphereFailure g (k - 2) 1 ∧ SphereFailure g k 1
P23081.sphereExceptional :
  (∃ g, SphereWitness 0 1 0 g ∧ BothEnergies 0 g ∧ SphereFailure g (0 - 2) 1) ∧
    (∃ g, SphereWitness 1 (-1) 1 g ∧ BothEnergies 1 g ∧ SphereFailure g (1 - 2) (-1) ∧ SphereFailure g 1 1) ∧
      ∃ g, SphereWitness 2 0 1 g ∧ BothEnergies 2 g ∧ SphereFailure g 2 1
P23081.forcedOne {p : R3 → ℝ} {m L : ℝ} (hp : RatioClass m L p) (hf : FixedMoments fun x => M x * p x)
  (hw : FixedWeightedEnergy (-1) fun x => M x * p x) : variationMoment p 1 + variationMoment p (-1) = 0
P23081.forcedThree {p : R3 → ℝ} {m L : ℝ} (hp : RatioClass m L p) (hf : FixedMoments fun x => M x * p x)
  (hw : FixedWeightedEnergy 1 fun x => M x * p x) : variationMoment p 3 = 3 * variationMoment p 1
P23081.exceptionalCancellation {g : ℝ → ℝ} (hs : ContDiff ℝ (↑⊤) (liftG g)) (hc : HasCompactSupport (liftG g)) :
  ∀ᶠ (e : ℝ) in nhds 0,
    FixedMoments (density g e) →
      FixedWeightedEnergy (-1) (density g e) →
        |entropy3 g 1 e + entropy3 g (-1) e| ≤ (energy 1 (liftG g) + energy (-1) (liftG g)) * e ^ 2
P23081.SphereWitness.schwartz {k a b : ℝ} {g : ℝ → ℝ} (hw : SphereWitness k a b g) :
  ∃ F, (∀ (e : ℝ) (x : R3), (F e) x = density g e x) ∧ Filter.Tendsto F (nhds 0) (nhds schwartzMaxwell)
def P23081.SphereWitness : ℝ → ℝ → ℝ → (ℝ → ℝ) → Prop :=
fun k a b g =>
  ContDiff ℝ (↑⊤) (liftG g) ∧
    HasCompactSupport (liftG g) ∧
      Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} ∧
        (∀ (e : ℝ), FixedMoments (density g e)) ∧
          (∀ (e : ℝ) (x : R3), 2 ≤ ‖x‖ → density g e x = M x) ∧
            (∀ᶠ (e : ℝ) in nhds 0, ∀ (u : R3), M u / 2 ≤ density g e u ∧ density g e u ≤ 3 * M u / 2) ∧
              FirstOrder g (k - 2) a ∧
                FirstOrder g k b ∧
                  ∀ (K : Kernel),
                    MeasureTheory.Integrable (sphereKernel K (formPair K (liftG g))) sphereBase ∧
                      0 < sphereQ K (liftG g) ∧
                        ∃ C,
                          0 ≤ C ∧
                            ∀ᶠ (e : ℝ) in nhds 0,
                              MeasureTheory.Integrable (sphereKernel K (entropyPair K (density g e))) sphereBase ∧
                                |sphereD K (density g e) - e ^ 2 * sphereQ K (liftG g)| ≤ C * |e| ^ 3
def P23081.SphereFailure : (ℝ → ℝ) → ℝ → ℝ → Prop :=
fun g q s =>
  ∀ (K : Kernel),
    (∀ᶠ (e : ℝ) in nhdsWithin 0 (Set.Ioi 0), e ≤ entropy3 g q (s * e)) ∧
      Filter.Tendsto (fun e => sphereD K (density g (s * e)) / entropy3 g q (s * e)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
def P23081.BothEnergies : ℝ → (ℝ → ℝ) → Prop :=
fun k g => ∀ (e : ℝ), FixedWeightedEnergy (k - 2) (density g e) ∧ FixedWeightedEnergy k (density g e)
def P23081.FixedMoments : (R3 → ℝ) → Prop :=
fun f => ∫ (x : R3), f x - M x = 0 ∧ ∫ (x : R3), (f x - M x) • x = 0 ∧ ∫ (x : R3), (f x - M x) * ‖x‖ ^ 2 = 0
def P23081.FixedWeightedEnergy : ℝ → (R3 → ℝ) → Prop :=
fun q f => ∫ (x : R3), (f x - M x) * (‖x‖ ^ 2 * speed x ^ q) = 0
def P23081.FirstOrder : (ℝ → ℝ) → ℝ → ℝ → Prop :=
fun g q c => ∃ C, 0 ≤ C ∧ ∀ᶠ (e : ℝ) in nhds 0, c * e ≤ entropy3 g q e ∧ entropy3 g q e ≤ c * e + C * e ^ 2
def P23081.entropy3 : (ℝ → ℝ) → ℝ → ℝ → ℝ :=
fun g q ε => ∫ (u : R3), speed u ^ q * density g ε u * Real.log (density g ε u / M u)
def P23081.density : (ℝ → ℝ) → ℝ → R3 → ℝ :=
fun g ε u => M u * (1 + ε * liftG g u)
```
