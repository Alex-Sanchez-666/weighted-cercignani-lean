# 10. particles · hard-spheres.tex L93–99

对任意有界可测 a，用任意点态界 K 代替上确界。经验量先乘 δ² 再扣除 Maxwell 均值。检测事件包含给定时刻的两项和归一化时间平均的两项。时间 t 可以是端点，结论没有断言所有时刻同时检测。θ 取 1/128。

## 论文原文

```tex
\begin{corollary}\label{particles}
There exists an exponent $\theta\in(0,1]$ such that, uniformly for $t\in[0,T]$ and small $\eps,\delta>0$,
\[
 \mathbb E\big|X_a(t)-S_a(t)\big|^2 \leq C\|a\|_\infty^2\delta^\theta .
\]
At any prescribed time $t\in[0,T]$, if $\delta^\theta=o(\eps^2)$, both empirical readings $X_{a_-}(t)$ and $X_{a_+}(t)$ (as well as their time averages over $[0,T]$) simultaneously exceed $\eps/4$ with probability tending to~$1$.
\end{corollary}
```

## 源码

- [CloudWindow.powerMSE](../../proofs/PowerReadings.lean#L42)
- [PaperCloud.particles](../../proofs/CommonWindow.lean#L8)
- [CloudWindow.evolved](../../proofs/EvolvePath.lean#L43)
- [CloudWindow.physicalDensity](../../proofs/PhysicalSeries.lean#L18)

## Lean 输出

```lean
P23081.CloudWindow.powerMSE {d t : ℝ} {h : R3 → ℝ} {T e A B : ℝ} {f : GasField} {K : ℝ} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (ht : t ∈ Set.Icc 0 T) (hd : d ∈ Set.Ioc 0 1) (hc : PhysicalPower f T d) (hs : 2 ≤ |Real.log d|)
  {b : R3 → ℝ} (hb : Measurable b) (hk : ∀ (v : R3), |b v| ≤ K) :
  ∫ (z : Cloud),
      |empiricalVelocity d b z - signal (f t) t b| ^
        2 ∂MeasureTheory.Measure.map (fun z => evolve d z t) (initialEnsemble h e d) ≤
    (9 + 4 * ballCap) * K ^ 2 * d ^ diameterPower
P23081.PaperCloud.particles {h : R3 → ℝ} {T A B t r c C : ℝ} {ι : Type} {l : Filter ι} {δ ε : ι → ℝ}
  (p : PaperCloud h T r A B c C) (hp : GasProfile h) (ht : t ∈ Set.Icc 0 T)
  (hd : Filter.Tendsto δ l (nhdsWithin 0 (Set.Ioi 0))) (he : Filter.Tendsto ε l (nhdsWithin 0 (Set.Ioi 0)))
  (hs : Filter.Tendsto (fun i => δ i ^ diameterPower / ε i ^ 2) l (nhds 0)) :
  Filter.Tendsto
    (fun i => (initialEnsemble h (ε i) (δ i)).real (fourReadings (evolve (δ i)) (windowAverage T) t (δ i) (ε i))) l
    (nhds 1)
P23081.CloudWindow.evolved {d : ℝ} {h : R3 → ℝ} {e T A B : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (hd : 0 < d) :
  ∀ᵐ (z : Cloud) ∂initialEnsemble h e d, ∀ (t : ℝ), 0 ≤ t → ParticlePath d 0 z t (evolve d z t)
P23081.CloudWindow.physicalDensity {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (hd : 0 < d) (ht : 0 ≤ t) (s : ℕ) :
  Measurable (physicalSeries f d t) ∧
    OrderedDensity (MeasureTheory.Measure.map (fun z => evolve d z t) (initialEnsemble h e d)) d (physicalSeries f d t)
def P23081.PhysicalPower : GasField → ℝ → ℝ → Prop :=
fun f T d =>
  ∀ t ∈ Set.Icc 0 T,
    ∀ (s : ℕ), ↑s ≤ |Real.log d| → ∫ (x : GasTuple s), |physicalSeries f d t x - tupleDensity f t x| ≤ d ^ diameterPower
def P23081.empiricalVelocity : ℝ → (R3 → ℝ) → Cloud → ℝ :=
fun d a z => d ^ 2 * ∑ i, a (z.snd.2 i) - ∫ (v : R3), a v * M v
def P23081.fourReadings : (Cloud → ℝ → Cloud) → MeasureTheory.Measure ℝ → ℝ → ℝ → ℝ → Set Cloud :=
fun F μ t d e =>
  {z |
    (e / 4 < observedSpeed F d slowScore z t ∧ e / 4 < observedSpeed F d fastScore z t) ∧
      e / 4 < ∫ (r : ℝ), observedSpeed F d slowScore z r ∂μ ∧ e / 4 < ∫ (r : ℝ), observedSpeed F d fastScore z r ∂μ}
def P23081.diameterPower : ℝ :=
1 / 128
def P23081.windowAverage : ℝ → MeasureTheory.Measure ℝ :=
fun T => (ENNReal.ofReal T)⁻¹ • MeasureTheory.volume.restrict (Set.Icc 0 T)
```
