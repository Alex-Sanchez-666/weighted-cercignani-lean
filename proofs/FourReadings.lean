import SignalTransport
open MeasureTheory Real Filter Set
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ : ℝ} {f : GasField} {P : Measure Cloud}
    {a : R3 → ℝ} {F : Cloud → ℝ → Cloud} {μ : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

noncomputable def missRate (e d θ : ℝ) := 16*((9+4*ballCap)*3^2*d^θ)/e^2

theorem CloudWindow.speedMiss (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (he : 0 < e) (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : Measurable (Function.uncurry F)) (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T)
    (hc : ∀ r ∈ Icc 0 T, TwoCorrelations (P.map (fun z => F z r)) f r d θ)
    (hs : a = slowScore ∨ a = fastScore) :
    P.real {z | observedSpeed F d a z t ≤ e/4} ≤ missRate e d θ ∧
    P.real {z | (∫ r, observedSpeed F d a z r ∂μ) ≤ e/4} ≤ missRate e d θ := by
  have hl (r) (hr : r ∈ Icc 0 T) : e/2 ≤ signalCurve f a r := by
    unfold signalCurve; linarith [(hw.signals r hr a hs).1]
  obtain ⟨hi,hb⟩ := hw.observedBound hp ht hd hq hf (hc t ht) hs
  refine ⟨missBound he (hl t ht) hi hb,?_⟩
  have ha := (scoreTest hp hs).1
  have hm := hw.signalMeas ha
  have hj : Integrable (signalCurve f a) μ := by
    refine (integrable_const (3/2*e)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hμ] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by positivity) (hl r hr))]
    exact (hw.signals r hr a hs).2
  refine averageMiss (Y := observedSpeed F d a) he hj (hμ.mono hl) ?_
    (hμ.mono fun r hr => hw.observedBound hp hr hd hq hf (hc r hr) hs)
  exact ((empiricalMeas d ha).comp hf).sub (hm.comp measurable_snd)

def fourReadings (F : Cloud → ℝ → Cloud) (μ : Measure ℝ) (t d e : ℝ) : Set Cloud :=
  {z | (e/4 < observedSpeed F d slowScore z t ∧ e/4 < observedSpeed F d fastScore z t) ∧
       (e/4 < ∫ r, observedSpeed F d slowScore z r ∂μ) ∧
       (e/4 < ∫ r, observedSpeed F d fastScore z r ∂μ)}

theorem CloudWindow.detectReadings (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (he : 0 < e) (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : Measurable (Function.uncurry F)) (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T)
    (hc : ∀ r ∈ Icc 0 T, TwoCorrelations (P.map (fun z => F z r)) f r d θ) :
    1-4*missRate e d θ ≤ P.real (fourReadings F μ t d e) := by
  obtain ⟨h₁,h₂⟩ := hw.speedMiss hp he ht hd hq hf hμ hc (Or.inl rfl)
  obtain ⟨h₃,h₄⟩ := hw.speedMiss hp he ht hd hq hf hμ hc (Or.inr rfl)
  exact detectFour h₁ h₃ h₂ h₄
end P23081
