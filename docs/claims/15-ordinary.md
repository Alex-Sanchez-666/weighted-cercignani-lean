# 15. ordinary · sampling.tex L105–111

ordinaryLaw 先限制 N≥s，再在有序无重复索引上均匀取样。区别于按下降阶乘重新加权的 pooledTuple。eventTV 是对可测事件取概率差绝对值的上确界。SamplingBounds 保留原文的两项速率。ordinaryLimit 允许 s、时间和振幅随 δ 一起变化。

## 论文原文

```tex
\begin{corollary}\label{ordinary}
Let $U_{s,t}$ denote the law of an ordered uniform sample of $s$ particles drawn without replacement conditional on $N\geq s$. In the regime of Theorem~\ref{best}, uniformly for $0\leq t\leq T$ and $1\leq s\leq|\log\delta|$,
\[
 \|U_{s,t}-g_{1,t}^{\otimes s}\|_{\rm TV}
 \leq C(\delta^{\theta/2}+s\delta^\theta).
\]
\end{corollary}
```

## 源码

- [PaperCloud.ordinaryLimit](../../review/ReviewLimits.lean#L19)
- [CloudWindow.samplingBounds](../../proofs/PowerCost.lean#L40)

## Lean 输出

```lean
P23081.PaperCloud.ordinaryLimit {h : R3 → ℝ} {T A B r c C : ℝ} (p : PaperCloud h T r A B c C) {ι : Type} {l : Filter ι}
  {δ ε τ : ι → ℝ} {s : ι → ℕ} {g : ι → GasField} (hd : Filter.Tendsto δ l (nhdsWithin 0 (Set.Ioi 0)))
  (hu :
    ∀ᶠ (i : ι) in l,
      ε i ∈ Set.Ioc 0 r ∧ CloudWindow h T (ε i) A B (g i) ∧ τ i ∈ Set.Icc 0 T ∧ 1 ≤ s i ∧ ↑(s i) ≤ |Real.log (δ i)|) :
  Filter.Tendsto
    (fun i =>
      have P := MeasureTheory.Measure.map (fun z => evolve (δ i) z (τ i)) (initialEnsemble h (ε i) (δ i));
      eventTV (ordinaryLaw P (s i)) (sample (profileLaw (normalizedOne (firstSeries (g i) (δ i) (τ i)))) (s i)))
    l (nhds 0)
P23081.CloudWindow.samplingBounds {d : ℝ} {h : R3 → ℝ} {T e A B : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (he : e ∈ Set.Ioc 0 1) (hT : T ≤ treeWindow) (hd : d ∈ Set.Ioc 0 (1 / 8))
  (hc : PhysicalPower f T d) (hs : 2 ≤ |Real.log d|) (hk : d ^ diameterPower ≤ 1 / 2) : SamplingBounds h f T e A d
def P23081.ordinaryLaw : MeasureTheory.Measure Cloud → (s : ℕ) → MeasureTheory.Measure (GasTuple s) :=
fun P s => drawNormalized P s (eligible s)
def P23081.draw : (s : ℕ) → Cloud → MeasureTheory.Measure (GasTuple s) :=
fun s z =>
  ENNReal.ofReal (↑(z.fst.descFactorial s))⁻¹ •
    MeasureTheory.Measure.sum fun i => MeasureTheory.Measure.dirac (picked i z.snd)
def P23081.drawNormalized : MeasureTheory.Measure Cloud → (s : ℕ) → (Cloud → ℝ) → MeasureTheory.Measure (GasTuple s) :=
fun P s w => ENNReal.ofReal (∫ (z : Cloud), w z ∂P)⁻¹ • drawMeasure P s w
def P23081.eligible : ℕ → Cloud → ℝ :=
fun s z => if s ≤ z.fst then 1 else 0
def P23081.eventTV.{u_1} : {X : Type u_1} →
  [inst : MeasurableSpace X] → MeasureTheory.Measure X → MeasureTheory.Measure X → ℝ :=
fun {X} [MeasurableSpace X] P Q => ⨆ E, |P.real ↑E - Q.real ↑E|
def P23081.tupleCount : ℝ → ℕ → ℕ → ℝ :=
fun d s n => (d ^ 2) ^ s * ↑(n.descFactorial s)
```
