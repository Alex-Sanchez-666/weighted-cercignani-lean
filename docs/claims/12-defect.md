# 12. defect · information.tex L14–23

对足够小的 δ，先统一选取范围，再对所有小 ε 及区间内每个时刻给出同一个上界，等价于原文上确界估计。初值是 δ/(12√π) 加二阶误差。这里 J 的系数是 δ²，参照律保留 Poisson 计数。paperDefect 直接用无标号快照及球面耗散。

## 论文原文

```tex
\begin{theorem}\label{defect}
With the exponent $\theta\in(0,1]$ of Corollary~\ref{particles}, for all sufficiently small $\delta>0$,
\begin{equation}\label{bridge}
 \sup_{0\leq t\leq T}
 \left|J_\delta(t)-J_\delta(0)-\int_0^t\mathcal P(s)\dd s\right|
 \leq C\delta^\theta(1+|\log\delta|),\qquad
 J_\delta(0)=\frac{\delta}{12\sqrt\pi}+O(\delta^2) ,
\end{equation}
with constants uniform over the preparations in Theorem~\ref{cloud}. In particular, at fixed small $\eps>0$, the limiting dynamical increase in global information cost over $[0,T]$ is $\Theta(\eps^2)$, whereas both macroscopic speed signals $S_{a_\pm}(t)$ remain $\Theta(\eps)$.
\end{theorem}
```

## 源码

- [PaperCloud.paperDefect](../../review/ReviewDefect.lean#L20)
- [PaperCloud.fixedInformation](../../proofs/FixedInformation.lean#L20)
- [CloudWindow.unorderedInformation](../../proofs/UnorderedInformation.lean#L9)

## Lean 输出

```lean
P23081.PaperCloud.paperDefect {h : R3 → ℝ} {T A B r c C : ℝ} (p : PaperCloud h T r A B c C) (hp : GasProfile h) :
  ∀ᶠ (d : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    ∀ e ∈ Set.Ioc 0 r,
      ∀ (f : GasField),
        CloudWindow h T e A B f →
          0 < snapshotCost h f e d 0 ∧
            |snapshotCost h f e d 0 - d / (12 * √Real.pi)| ≤ exclusionError * d ^ 2 ∧
              ∀ t ∈ Set.Icc 0 T,
                |snapshotCost h f e d t - snapshotCost h f e d 0 -
                      ∫ (s : ℝ) in Set.Ioc 0 t, ∫ (x : R3), sphereD hardSection (f s x)| ≤
                  2 * logTestConst * bridgeScale d diameterPower
P23081.PaperCloud.fixedInformation {h : R3 → ℝ} {T e A B r c C : ℝ} (p : PaperCloud h T r A B c C)
  (he : e ∈ Set.Ioc 0 r) :
  ∃ f,
    CloudWindow h T e A B f ∧
      gasBudget f T ∈ Set.Icc (c * e ^ 2) (C * e ^ 2) ∧
        Filter.Tendsto (fun d => informationRise h f e d T) (nhdsWithin 0 (Set.Ioi 0)) (nhds (gasBudget f T))
P23081.CloudWindow.unorderedInformation {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} (hw : CloudWindow h T e A B f)
  (hp : GasProfile h) (ht : t ∈ Set.Icc 0 T) (hd : d ∈ Set.Ioc 0 1) (hs : 2 ≤ |Real.log d|) (hc : PhysicalPower f T d) :
  have R := MeasureTheory.Measure.map (fun z => evolve d z t) (initialEnsemble h e d);
  have Q := poissonCloud (d ^ 2)⁻¹ (profileLaw (gasSection f t));
  have J :=
    InformationTheory.klDiv (MeasureTheory.Measure.map forgetLabels R) (MeasureTheory.Measure.map forgetLabels Q);
  J ≠ ⊤ ∧ informationCost d R (gasSection f t) = d ^ 2 * J.toReal
def P23081.snapshotCost : (R3 → ℝ) → GasField → ℝ → ℝ → ℝ → ℝ :=
fun h f e d t =>
  have R := MeasureTheory.Measure.map (fun z => forgetLabels (evolve d z t)) (initialEnsemble h e d);
  have Q := MeasureTheory.Measure.map forgetLabels (poissonCloud (d ^ 2)⁻¹ (profileLaw (gasSection f t)));
  d ^ 2 * (InformationTheory.klDiv R Q).toReal
def P23081.InformationBounds : (R3 → ℝ) → GasField → ℝ → ℝ → ℝ → Prop :=
fun h f T e d =>
  have J := informationCost d (initialEnsemble h e d) (gasSection f 0);
  0 < J ∧
    |J - d / (12 * √Real.pi)| ≤ exclusionError * d ^ 2 ∧
      ∀ t ∈ Set.Icc 0 T, |informationRise h f e d t - gasBudget f t| ≤ 2 * logTestConst * bridgeScale d diameterPower
def P23081.informationRise : (R3 → ℝ) → GasField → ℝ → ℝ → ℝ → ℝ :=
fun h f e d t =>
  informationCost d (MeasureTheory.Measure.map (fun z => evolve d z t) (initialEnsemble h e d)) (gasSection f t) -
    informationCost d (initialEnsemble h e d) (gasSection f 0)
def P23081.bridgeScale : ℝ → ℝ → ℝ :=
fun δ θ => δ ^ θ * (1 + |Real.log δ|)
```
