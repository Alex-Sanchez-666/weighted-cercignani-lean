# 11. test · hard-spheres.tex L120–126

风险按两个错误概率之和的一半取下确界。任意非负观测时刻含随序列变化的时刻，有限 τ 包含 0，发散时另证极限 0。时间轨道含 0。movieSmall 给出同一参数下的精确相等。另补了正文末尾的无标号 KL 守恒与 I_h 的展开，未推导受限读数的动力学中心极限定理。

## 论文原文

```tex
\begin{proposition}\label{test}
Assign the two preparations equal prior probabilities $1/2$. As $\delta,\eps\downarrow 0$ with $\eps/\delta\to\tau\in[0,\infty]$, the minimal Bayes error probability for distinguishing $P_\eps^\delta(t)$ from $P_0^\delta(t)$ at any time $t\geq 0$ converges to
\[
 G\!\left(-\tfrac12\tau\sqrt{I_h}\right)
\]
(interpreted as $0$ when $\tau=\infty$). Observing the entire microscopic trajectory over time yields the exact same optimal error probability.
\end{proposition}
```

## 源码

- [movingSnapshotTesting](../../proofs/PhysicalTesting.lean#L5)
- [trajectoryTesting](../../proofs/WholeTrajectory.lean#L30)
- [movieSmall](../../proofs/WholeTrajectory.lean#L43)
- [CloudWindow.testingInformation](../../review/ReviewTesting.lean#L7)
- [kineticInitialEq](../../review/ReviewThermal.lean#L19)

## Lean 输出

```lean
P23081.movingSnapshotTesting.{u_1} {ι : Type u_1} {l : Filter ι} [l.IsCountablyGenerated] {ε δ t : ι → ℝ}
  (he : Filter.Tendsto ε l (nhdsWithin 0 (Set.Ioi 0))) (hd : Filter.Tendsto δ l (nhdsWithin 0 (Set.Ioi 0)))
  (hpδ : ∀ (i : ι), 0 < δ i) (ht : ∀ (i : ι), 0 ≤ t i) {h : R3 → ℝ} (hp : GasProfile h) :
  (∀ (τ : ℝ),
      0 ≤ τ →
        Filter.Tendsto (fun i => ε i / δ i) l (nhds τ) →
          Filter.Tendsto (fun i => observedError (snapshotFlow (δ i) (t i)) h (ε i) (δ i)) l
            (nhds (normalCDF (-(τ * √(energy 0 h)) / 2)))) ∧
    (Filter.Tendsto (fun i => ε i / δ i) l Filter.atTop →
      Filter.Tendsto (fun i => observedError (snapshotFlow (δ i) (t i)) h (ε i) (δ i)) l (nhds 0))
P23081.trajectoryTesting.{u_1} {ι : Type u_1} {l : Filter ι} [l.IsCountablyGenerated] {ε δ : ι → ℝ}
  (he : Filter.Tendsto ε l (nhdsWithin 0 (Set.Ioi 0))) (hd : Filter.Tendsto δ l (nhdsWithin 0 (Set.Ioi 0)))
  (hpδ : ∀ (i : ι), 0 < δ i) {h : R3 → ℝ} (hp : GasProfile h) :
  (∀ (τ : ℝ),
      0 ≤ τ →
        Filter.Tendsto (fun i => ε i / δ i) l (nhds τ) →
          Filter.Tendsto (fun i => observedError (movie (δ i)) h (ε i) (δ i)) l
            (nhds (normalCDF (-(τ * √(energy 0 h)) / 2)))) ∧
    (Filter.Tendsto (fun i => ε i / δ i) l Filter.atTop →
      Filter.Tendsto (fun i => observedError (movie (δ i)) h (ε i) (δ i)) l (nhds 0))
P23081.movieSmall {h : R3 → ℝ} (hp : GasProfile h) :
  ∀ᶠ (e : ℝ) in nhds 0,
    ∀ (d : ℝ), 0 < d → ∀ (t : ℝ), 0 ≤ t → observedError (movie d) h e d = observedError (snapshotFlow d t) h e d
P23081.CloudWindow.testingInformation {h : R3 → ℝ} {T e A B d t L : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (hd : 0 < d) (ht : 0 ≤ t) (hl : 0 < L) (hh : ∀ (x : R3), |h x| ≤ L) (he : 0 < e)
  (hs : e * L ≤ 1 / 2) :
  have obs := fun a s => MeasureTheory.Measure.map (fun z => forgetLabels (evolve d z s)) (initialEnsemble h a d);
  have J := fun s => InformationTheory.klDiv (obs e s) (obs 0 s);
  have n := meanN (d ^ 2)⁻¹ d;
  J t = J 0 ∧
    J t ≠ ⊤ ∧
      (J t).toReal = n * kineticInitial h e ∧
        |kineticInitial h e - e ^ 2 * energy 0 h / 2| ≤ e ^ 3 * L * energy 0 h ∧
          |(J t).toReal - n * (e ^ 2 * energy 0 h / 2)| ≤ n * (e ^ 3 * L * energy 0 h)
P23081.kineticInitialEq {h : R3 → ℝ} {e B : ℝ} (hp : GasProfile h) (hb : 0 < B) (hh : ∀ (x : R3), |h x| ≤ B)
  (he : 0 < e) (ht : e * B ≤ 1 / 2) : kineticInitial h e = E 0 (perturb h e)
def P23081.bayes.{u_1} : {X : Type u_1} →
  [inst : MeasurableSpace X] → MeasureTheory.Measure X → MeasureTheory.Measure X → ℝ :=
fun {X} [MeasurableSpace X] P Q => sInf (risks P Q)
def P23081.risks.{u_1} : {X : Type u_1} →
  [inst : MeasurableSpace X] → MeasureTheory.Measure X → MeasureTheory.Measure X → Set ℝ :=
fun {X} [MeasurableSpace X] P Q => {r | ∃ s, MeasurableSet s ∧ (P.real s + Q.real sᶜ) / 2 = r}
def P23081.observedError.{u_2} : {Y : Type u_2} → [MeasurableSpace Y] → (Snapshot → Y) → (R3 → ℝ) → ℝ → ℝ → ℝ :=
fun {Y} [MeasurableSpace Y] f h e d =>
  bayes (MeasureTheory.Measure.map (f ∘ forgetLabels) (initialLaw d maxwellLaw))
    (MeasureTheory.Measure.map (f ∘ forgetLabels) (initialLaw d (preparation (perturb h e))))
def P23081.snapshotFlow : ℝ → ℝ → Snapshot → Snapshot :=
fun d t => liftSnapshot fun z => evolve d z t
def P23081.movie : ℝ → Snapshot → ↑(Set.Ici 0) → Snapshot :=
fun d y t => snapshotFlow d (↑t) y
def P23081.normalCDF : ℝ → ℝ :=
fun x => ∫ (u : ℝ) in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 u
def P23081.kineticInitial : (R3 → ℝ) → ℝ → ℝ :=
fun h e => ∫ (z : GasState), initialCloud h e z.1 z.2 * Real.log (initialCloud h e z.1 z.2 / freeCloud 0 z.1 z.2)
```
