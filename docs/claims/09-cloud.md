# 9. cloud · hard-spheres.tex L36–49

gasProfileExists 提供支撑及归一化。PaperCloud.mild 在共用时间 T、振幅半径 r 下给出解族。初始局部矩由 localMatch 保证。两个有界读数使用速度倒数与截断在 3 的速度。moving 则使用未截断的 ±1 次权。硬球核是 |u|/4，paperBudget 给出与原文球面积分相同的预算。

## 论文原文

```tex
\begin{theorem}\label{cloud}
There exist constants $T,c,C>0$ independent of $\eps$ such that, for all sufficiently small $\eps>0$, the mild solution $f_\eps$ to the hard-sphere Boltzmann equation on $[0,T]\times\R^6$ satisfies
\begin{align}
 \tfrac12\eps\leq S_a(t)&\leq \tfrac32\eps
       &&(a=a_-,a_+,\quad 0\leq t\leq T),\label{signal}\\
 c\eps^2\leq\int_0^T\mathcal P(t)\dd t&\leq C\eps^2 .\label{budget}
\end{align}
Moreover, uniformly for $t\in[0,T]$ and $q\in\{-1,1\}$,
\begin{equation}\label{moving}
 \int_{\R^6} w_q(|v|) f_\eps(t,z)\log\frac{f_\eps(t,z)}{F(t,z)}\dd z
   =\int_{\R^6} w_q(|v|)\big(f_\eps(t,z)-F(t,z)\big)\dd z+O(\eps^2)
   =\eps+O(t\eps+\eps^2).
\end{equation}
\end{theorem}
```

## 源码

- [gasProfileExists](../../proofs/GasProfile.lean#L18)
- [paperGas](../../proofs/CommonWindow.lean#L33)
- [paperCloudExists](../../proofs/UniformInformation.lean#L33)
- [GasMild.unique](../../proofs/GasMild.lean#L40)
- [GasMild.impactLaw](../../proofs/ImpactOperator.lean#L45)
- [CloudWindow.paperBudget](../../review/ReviewSampler.lean#L30)
- [CloudWindow.hTheorem](../../proofs/HardSphereBalance.lean#L9)

## Lean 输出

```lean
P23081.gasProfileExists : ∃ h, GasProfile h
P23081.paperGas :
  ∃ h T r A B c C,
    GasProfile h ∧
      PaperCloud h T r A B c C ∧
        ∃ g, ∀ e ∈ Set.Ioc 0 r, CloudWindow h T e A B (g e) ∧ gasBudget (g e) T ∈ Set.Icc (c * e ^ 2) (C * e ^ 2)
P23081.paperCloudExists {h : R3 → ℝ} (hp : GasProfile h) : ∃ T r A B c C, PaperCloud h T r A B c C
P23081.GasMild.unique {T e : ℝ} {h : R3 → ℝ} {f g : GasField} (ht : GasTime T) (hf : GasMild h e T f)
  (hg : GasMild h e T g) (t : ℝ) : t ∈ Set.Icc 0 T → ∀ (x v : R3), f t x v = g t x v
P23081.GasMild.impactLaw {h : R3 → ℝ} {T e t : ℝ} {f : GasField} (hf : GasMild h e T f) (ht : t ∈ Set.Icc 0 T)
  (x v : R3) : f t x v = initialCloud h e (back t 0 x v) v + ∫ (s : ℝ) in Set.Ioc 0 t, impactQ (f s (back t s x v)) v
P23081.CloudWindow.paperBudget {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField} (hw : CloudWindow h T e A B f) :
  gasBudget f t = ∫ (s : ℝ) in Set.Ioc 0 t, ∫ (x : R3), sphereD hardSection (f s x)
P23081.CloudWindow.hTheorem {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (ht : t ∈ Set.Icc 0 T) :
  crossLog (gasSection f 0) (gasSection f 0) - crossLog (gasSection f t) (gasSection f t) = gasBudget f t
structure P23081.GasProfile (h : R3 → ℝ) : Prop
number of parameters: 1
fields:
  P23081.GasProfile.smooth : ContDiff ℝ (↑⊤) h
  P23081.GasProfile.compact : HasCompactSupport h
  P23081.GasProfile.radial : ∀ (x y : R3), ‖x‖ = ‖y‖ → h x = h y
  P23081.GasProfile.support : Function.support h ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
  P23081.GasProfile.mass : ∫ (x : R3), M x * h x = 0
  P23081.GasProfile.momentumZero : ∫ (x : R3), (M x * h x) • x = 0
  P23081.GasProfile.kinetic : ∫ (x : R3), M x * h x * ‖x‖ ^ 2 = 0
  P23081.GasProfile.minus : ∫ (x : R3), M x * h x * speed x ^ (-1) = 1
  P23081.GasProfile.plus : ∫ (x : R3), M x * h x * speed x ^ 1 = 1
constructor:
  P23081.GasProfile.mk {h : R3 → ℝ} (smooth : ContDiff ℝ (↑⊤) h) (compact : HasCompactSupport h)
    (radial : ∀ (x y : R3), ‖x‖ = ‖y‖ → h x = h y) (support : Function.support h ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2})
    (mass : ∫ (x : R3), M x * h x = 0) (momentumZero : ∫ (x : R3), (M x * h x) • x = 0)
    (kinetic : ∫ (x : R3), M x * h x * ‖x‖ ^ 2 = 0) (minus : ∫ (x : R3), M x * h x * speed x ^ (-1) = 1)
    (plus : ∫ (x : R3), M x * h x * speed x ^ 1 = 1) : GasProfile h
structure P23081.PaperCloud (h : R3 → ℝ) (T r A B c C : ℝ) : Prop
number of parameters: 7
fields:
  P23081.PaperCloud.time : GasTime T
  P23081.PaperCloud.radius : r ∈ Set.Ioc 0 1
  P23081.PaperCloud.lower : 0 < c
  P23081.PaperCloud.upper : 0 < C
  P23081.PaperCloud.mild : ∀ e ∈ Set.Ioc 0 r,
      ∃ f, CloudWindow h T e A B f ∧ gasBudget f T ∈ Set.Icc (c * e ^ 2) (C * e ^ 2)
  P23081.PaperCloud.uniform : ∀ᶠ (d : ℝ) in nhdsWithin 0 (Set.Ioi 0),
      d ∈ Set.Ioc 0 1 ∧
        2 ≤ |Real.log d| ∧
          PhysicalPower freeCloud T d ∧
            ∀ e ∈ Set.Ioc 0 r,
              ∀ (f : GasField),
                CloudWindow h T e A B f →
                  PhysicalPower f T d ∧
                    InformationBounds h f T e d ∧ InitialSamplingBounds h f e d ∧ SamplingBounds h f T e A d
constructor:
  P23081.PaperCloud.mk {h : R3 → ℝ} {T r A B c C : ℝ} (time : GasTime T) (radius : r ∈ Set.Ioc 0 1) (lower : 0 < c)
    (upper : 0 < C)
    (mild : ∀ e ∈ Set.Ioc 0 r, ∃ f, CloudWindow h T e A B f ∧ gasBudget f T ∈ Set.Icc (c * e ^ 2) (C * e ^ 2))
    (uniform :
      ∀ᶠ (d : ℝ) in nhdsWithin 0 (Set.Ioi 0),
        d ∈ Set.Ioc 0 1 ∧
          2 ≤ |Real.log d| ∧
            PhysicalPower freeCloud T d ∧
              ∀ e ∈ Set.Ioc 0 r,
                ∀ (f : GasField),
                  CloudWindow h T e A B f →
                    PhysicalPower f T d ∧
                      InformationBounds h f T e d ∧ InitialSamplingBounds h f e d ∧ SamplingBounds h f T e A d) :
    PaperCloud h T r A B c C
structure P23081.CloudWindow (h : R3 → ℝ) (T e A B : ℝ) (f : GasField) : Prop
number of parameters: 6
fields:
  P23081.CloudWindow.time : GasTime T
  P23081.CloudWindow.small : ∀ (v : R3), |e * h v| ≤ 1 / 2
  P23081.CloudWindow.mild : GasMild h e T f
  P23081.CloudWindow.close : GasBound (f - freeCloud) T (A * e)
  P23081.CloudWindow.firstOrder : GasBound (fun t x v => (f t x v - freeCloud t x v) / e - freeCloud t x v * h v) T
      (B * √T)
  P23081.CloudWindow.lower : ∀ t ∈ Set.Icc 0 T,
      ∀ (x v : R3), 1 / 2 * freeCloud t x v * Real.exp (-lossCoeff * t * speed v) ≤ f t x v
  P23081.CloudWindow.signals : ∀ t ∈ Set.Icc 0 T,
      ∀ (a : R3 → ℝ), a = slowScore ∨ a = fastScore → signal (f t) t a ∈ Set.Icc (1 / 2 * e) (3 / 2 * e)
  P23081.CloudWindow.moving : ∀ t ∈ Set.Icc 0 T,
      ∀ (q : ℝ),
        q = -1 ∨ q = 1 →
          let a := fun v => speed v ^ q;
          |movingEntropy f t a - signal (f t) t a| ≤ movingRate A * e ^ 2 ∧
            |signal (f t) t a - e| ≤ signalRate A * t * e ∧
              |movingEntropy f t a - e| ≤ signalRate A * t * e + movingRate A * e ^ 2
constructor:
  P23081.CloudWindow.mk {h : R3 → ℝ} {T e A B : ℝ} {f : GasField} (time : GasTime T)
    (small : ∀ (v : R3), |e * h v| ≤ 1 / 2) (mild : GasMild h e T f) (close : GasBound (f - freeCloud) T (A * e))
    (firstOrder : GasBound (fun t x v => (f t x v - freeCloud t x v) / e - freeCloud t x v * h v) T (B * √T))
    (lower : ∀ t ∈ Set.Icc 0 T, ∀ (x v : R3), 1 / 2 * freeCloud t x v * Real.exp (-lossCoeff * t * speed v) ≤ f t x v)
    (signals :
      ∀ t ∈ Set.Icc 0 T,
        ∀ (a : R3 → ℝ), a = slowScore ∨ a = fastScore → signal (f t) t a ∈ Set.Icc (1 / 2 * e) (3 / 2 * e))
    (moving :
      ∀ t ∈ Set.Icc 0 T,
        ∀ (q : ℝ),
          q = -1 ∨ q = 1 →
            let a := fun v => speed v ^ q;
            |movingEntropy f t a - signal (f t) t a| ≤ movingRate A * e ^ 2 ∧
              |signal (f t) t a - e| ≤ signalRate A * t * e ∧
                |movingEntropy f t a - e| ≤ signalRate A * t * e + movingRate A * e ^ 2) :
    CloudWindow h T e A B f
structure P23081.GasMild (h : R3 → ℝ) (e T : ℝ) (f : GasField) : Prop
number of parameters: 4
fields:
  P23081.GasMild.control : GasControl f T gasRadius
  P23081.GasMild.nonneg : ∀ t ∈ Set.Icc 0 T, ∀ (x v : R3), 0 ≤ f t x v
  P23081.GasMild.law : ∀ t ∈ Set.Icc 0 T, ∀ (x v : R3), f t x v = initialCloud h e (back t 0 x v) v + duhamel f f t x v
constructor:
  P23081.GasMild.mk {h : R3 → ℝ} {e T : ℝ} {f : GasField} (control : GasControl f T gasRadius)
    (nonneg : ∀ t ∈ Set.Icc 0 T, ∀ (x v : R3), 0 ≤ f t x v)
    (law : ∀ t ∈ Set.Icc 0 T, ∀ (x v : R3), f t x v = initialCloud h e (back t 0 x v) v + duhamel f f t x v) :
    GasMild h e T f
def P23081.slowScore : R3 → ℝ :=
fun v => (speed v)⁻¹
def P23081.fastScore : R3 → ℝ :=
fun v => min (speed v) 3
def P23081.movingEntropy : GasField → ℝ → (R3 → ℝ) → ℝ :=
fun f t a => ∫ (z : GasState), a z.2 * (f t z.1 z.2 * Real.log (f t z.1 z.2 / freeCloud t z.1 z.2))
def P23081.gasBudget : GasField → ℝ → ℝ :=
fun f T => ∫ (t : ℝ) in Set.Ioc 0 T, gasProduction f t
```
