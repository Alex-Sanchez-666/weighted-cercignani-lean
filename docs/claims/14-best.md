# 14. best · sampling.tex L13–25

最佳采样保留真实粒子数分布，按平均粒子数归一化。paperOptimizer 直接在无标号配置证明可达到且唯一到几乎处处。initialPool 连接两个初始剖面写法。paperBest 给出初始及动态界。SamplingBounds 还给出有序元组的少样本 KL，InitialSamplingBounds 给计数 KL。bestLimit 给出摘要里的极限。

## 论文原文

```tex
\begin{theorem}\label{best}
After decreasing $T>0$ if necessary, let $L_\delta=1+|\log\delta|$ and take $\theta\in(0,1]$ as in Corollary~\ref{particles} (reducing $\theta$ if needed). Uniformly for $0\leq t\leq T$ and $1\leq s\leq|\log\delta|$, with $f_t=f_\eps(t)$,
\begin{align}
 \operatorname{KL}(g_{s,t}\mid f_t^{\otimes s})
    &\leq C\delta^\theta L_\delta ,\label{few}\\
 \left|C_\delta(t)-C_\delta(0)-\int_0^t\mathcal P(r)\dd r\right|
    &\leq C\delta^\theta L_\delta .\label{many}
\end{align}
For each $t\in[0,T]$, the infimum defining $C_\delta(t)$ is uniquely attained (up to Lebesgue-null sets) at $g=g_{1,t}$. Moreover, at $t=0$ one has $\operatorname{KL}(\pi_\delta\mid\operatorname{Pois}(\delta^{-2}))=O(1)$, $\operatorname{KL}(g_{1,0}\mid f_0)=O(\delta^2)$, and the exact initial correlation cost
\begin{equation}\label{initC}
 C_\delta(0)=\frac{\delta}{12\sqrt\pi}+O(\delta^2).
\end{equation}
\end{theorem}
```

## 源码

- [PaperCloud.paperBest](../../review/ReviewBest.lean#L20)
- [CloudWindow.paperOptimizer](../../review/ReviewSampler.lean#L10)
- [CloudWindow.initialPool](../../review/ReviewBest.lean#L12)
- [PaperCloud.bestLimit](../../review/ReviewLimits.lean#L7)
- [CloudWindow.samplingBounds](../../proofs/PowerCost.lean#L40)

## Lean 输出

```lean
P23081.PaperCloud.paperBest {h : R3 → ℝ} {T A B r c C : ℝ} (p : PaperCloud h T r A B c C) (hp : GasProfile h) :
  ∀ᶠ (d : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    ∀ e ∈ Set.Ioc 0 r,
      ∀ (f : GasField),
        CloudWindow h T e A B f →
          |(optimalCost h e d 0).toReal - d / (12 * √Real.pi)| ≤ baselineError * d ^ 2 ∧
            InformationTheory.klDiv (profileLaw (normalizedOne (firstSeries f d 0))) (profileLaw (gasSection f 0)) ≤
                ENNReal.ofReal (2 * (excludedCoeff * d) ^ 2) ∧
              ∀ t ∈ Set.Icc 0 T,
                optimalCost h e d t ≠ ⊤ ∧
                  |(optimalCost h e d t).toReal - (optimalCost h e d 0).toReal -
                        ∫ (s : ℝ) in Set.Ioc 0 t, ∫ (x : R3), sphereD hardSection (f s x)| ≤
                    manyRate treeRadius (T * |budgetRate A|) * bridgeScale d diameterPower
P23081.CloudWindow.paperOptimizer {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (ht : t ∈ Set.Icc 0 T) (hd : d ∈ Set.Ioc 0 1) :
  have P := MeasureTheory.Measure.map (fun z => evolve d z t) (initialEnsemble h e d);
  have π₀ := countLaw (d ^ 2)⁻¹ d;
  have F := unorderedRisk P π₀;
  have n := meanN (d ^ 2)⁻¹ d;
  samplingCost P π₀ n = (⨅ g, F g) / ENNReal.ofReal n ∧
    ∃ u,
      u.val = normalizedOne (firstSeries f d t) ∧
        F u = ⨅ g, F g ∧ F u ≠ ⊤ ∧ ∀ (g : SamplerProfile), F g = ⨅ g, F g ↔ g.val =ᵐ[MeasureTheory.volume] u.val
P23081.CloudWindow.initialPool {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (hd : d ∈ Set.Ioc 0 1) :
  normalizedOne (firstSeries f d 0) =ᵐ[MeasureTheory.volume] normalizedOne (firstProfile f d)
P23081.PaperCloud.bestLimit {h : R3 → ℝ} {T e A B t r c C : ℝ} {f : GasField} (p : PaperCloud h T r A B c C)
  (hp : GasProfile h) (he : e ∈ Set.Ioc 0 r) (hw : CloudWindow h T e A B f) (ht : t ∈ Set.Icc 0 T) :
  Filter.Tendsto (fun d => (optimalCost h e d t).toReal - (optimalCost h e d 0).toReal) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (∫ (s : ℝ) in Set.Ioc 0 t, ∫ (x : R3), sphereD hardSection (f s x)))
P23081.CloudWindow.samplingBounds {d : ℝ} {h : R3 → ℝ} {T e A B : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (he : e ∈ Set.Ioc 0 1) (hT : T ≤ treeWindow) (hd : d ∈ Set.Ioc 0 (1 / 8))
  (hc : PhysicalPower f T d) (hs : 2 ≤ |Real.log d|) (hk : d ^ diameterPower ≤ 1 / 2) : SamplingBounds h f T e A d
structure P23081.SamplerProfile : Type
number of parameters: 0
fields:
  P23081.SamplerProfile.val : GasState → ℝ
  P23081.SamplerProfile.meas : Measurable self.val
  P23081.SamplerProfile.nonneg : ∀ (x : GasState), 0 ≤ self.val x
  P23081.SamplerProfile.int : MeasureTheory.Integrable self.val MeasureTheory.volume
  P23081.SamplerProfile.mass : ∫ (z : GasState), self.val z = 1
constructor:
  P23081.SamplerProfile.mk (val : GasState → ℝ) (meas : Measurable val) (nonneg : ∀ (x : GasState), 0 ≤ val x)
    (int : MeasureTheory.Integrable val MeasureTheory.volume) (mass : ∫ (z : GasState), val z = 1) : SamplerProfile
def P23081.optimalCost : (R3 → ℝ) → ℝ → ℝ → ℝ → ENNReal :=
fun h e d t =>
  have P := MeasureTheory.Measure.map (fun z => evolve d z t) (initialEnsemble h e d);
  have π₀ := countLaw (d ^ 2)⁻¹ d;
  (⨅ g, unorderedRisk P π₀ g) / ENNReal.ofReal (meanN (d ^ 2)⁻¹ d)
def P23081.unorderedRisk : MeasureTheory.Measure Cloud → MeasureTheory.Measure ℕ → SamplerProfile → ENNReal :=
fun R π₀ g =>
  InformationTheory.klDiv (MeasureTheory.Measure.map forgetLabels R)
    (MeasureTheory.Measure.map forgetLabels (g.cloud π₀))
def P23081.InitialSamplingBounds : (R3 → ℝ) → GasField → ℝ → ℝ → Prop :=
fun h f e d =>
  have C := samplingCost (initialEnsemble h e d) (countLaw (d ^ 2)⁻¹ d) (meanN (d ^ 2)⁻¹ d);
  have G := profileLaw (normalizedOne (firstProfile f d));
  C ≠ ⊤ ∧
    |C.toReal - d / (12 * √Real.pi)| ≤ baselineError * d ^ 2 ∧
      InformationTheory.klDiv (countLaw (d ^ 2)⁻¹ d) (poissonLaw (d ^ 2)⁻¹) ≤ ENNReal.ofReal countCostConst ∧
        MeasureTheory.IsProbabilityMeasure G ∧
          InformationTheory.klDiv G (profileLaw (gasSection f 0)) ≤ ENNReal.ofReal (2 * (excludedCoeff * d) ^ 2)
def P23081.SamplingBounds : (R3 → ℝ) → GasField → ℝ → ℝ → ℝ → ℝ → Prop :=
fun h f T e A d =>
  ∀ t ∈ Set.Icc 0 T,
    have P := initialEnsemble h e d;
    have π₀ := countLaw (d ^ 2)⁻¹ d;
    have n := meanN (d ^ 2)⁻¹ d;
    have C := fun Q => samplingCost Q π₀ n;
    have Pt := MeasureTheory.Measure.map (fun z => evolve d z t) P;
    have u := normalizedOne (firstSeries f d t);
    C Pt ≠ ⊤ ∧
      C P ≠ ⊤ ∧
        |(C Pt).toReal - (C P).toReal - gasBudget f t| ≤
            manyRate treeRadius (T * |budgetRate A|) * bridgeScale d diameterPower ∧
          samplerInf Pt π₀ ≠ ⊤ ∧
            (∀ (g : SamplerProfile),
                InformationTheory.klDiv Pt (g.cloud π₀) = samplerInf Pt π₀ ↔ g.val =ᵐ[MeasureTheory.volume] u) ∧
              ∀ (s : ℕ),
                1 ≤ s →
                  ↑s ≤ |Real.log d| →
                    InformationTheory.klDiv (pooledTuple (physicalSeries f d t))
                          (sample (profileLaw (gasSection f t)) s) ≤
                        ENNReal.ofReal (fewRate treeRadius 1 * bridgeScale d diameterPower) ∧
                      MeasureTheory.IsProbabilityMeasure (ordinaryLaw Pt s) ∧
                        MeasureTheory.IsProbabilityMeasure (sample (profileLaw u) s) ∧
                          eventTV (ordinaryLaw Pt s) (sample (profileLaw u) s) ≤
                            ordinaryRate 1 * (d ^ (diameterPower / 2) + ↑s * d ^ diameterPower)
def P23081.pooledTuple : {s : ℕ} → (GasTuple s → ℝ) → MeasureTheory.Measure (GasTuple s) :=
fun {s} p => densityLaw MeasureTheory.volume fun x => p x / ∫ (z : GasTuple s), p z
```
