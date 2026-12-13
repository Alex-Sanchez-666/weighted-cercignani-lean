import AveragedDetection
open MeasureTheory Real Filter Set
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ : ℝ} {f : GasField} {P : Measure Cloud}
    {a : R3 → ℝ} {F : Cloud → ℝ → Cloud}

def TwoCorrelations (P : Measure Cloud) (f : GasField) (t d θ : ℝ) : Prop :=
  ∃ (q : GasState → ℝ) (p : GasTuple 2 → ℝ), FirstIntensity d P q ∧ Integrable q ∧
    OrderedDensity P d p ∧ Measurable p ∧
    (∫ z, |q z-gasSection f t z|) + (∫ x, |p x-restrictedProduct f t d x|) ≤ 2*d^θ

noncomputable def observedSpeed (F : Cloud → ℝ → Cloud) (d : ℝ) (a : R3 → ℝ)
    (z : Cloud) (t : ℝ) := empiricalVelocity d a (F z t)

noncomputable def signalCurve (f : GasField) (a : R3 → ℝ) (t : ℝ) := signal (f t) t a

theorem CloudWindow.signalMeas (hw : CloudWindow h T e A B f) (ha : Measurable a) :
    Measurable (signalCurve f a) := by
  have hh : Measurable (Function.uncurry fun t (z : GasState) =>
      a z.2 * (f t z.1 z.2 - freeCloud t z.1 z.2)) :=
    (ha.comp (measurable_snd.comp measurable_snd)).mul
      ((hw.mild.control.meas.eval measurable_fst (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)).sub
       ((freeControl (T := 0)).meas.eval measurable_fst (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)))
  exact hh.stronglyMeasurable.integral_prod_right.measurable

theorem empiricalMeas (d : ℝ) (ha : Measurable a) : Measurable (empiricalVelocity d a) :=
  ((particleSumMeas (ha.comp measurable_snd)).const_mul (d^2)).sub measurable_const

theorem scoreTest (hp : GasProfile h) (hs : a = slowScore ∨ a = fastScore) :
    Measurable a ∧ ∀ v, |a v| ≤ 3 := by
  rcases hs with rfl|rfl
  · refine ⟨(slowGasScore hp).meas,fun v => ?_⟩
    rw [abs_of_nonneg (scoreBounds v).1.1]
    linarith [(scoreBounds v).1.2]
  refine ⟨(fastGasScore hp).meas,fun v => ?_⟩
  rw [abs_of_nonneg (zero_le_one.trans (scoreBounds v).2.1)]
  exact (scoreBounds v).2.2

theorem CloudWindow.observedBound [IsProbabilityMeasure P]
    (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : Measurable (Function.uncurry F))
    (hc : TwoCorrelations (P.map (fun z => F z t)) f t d θ)
    (hs : a = slowScore ∨ a = fastScore) :
    Integrable (fun z => (observedSpeed F d a z t-signalCurve f a t)^2) P ∧
    (∫ z, (observedSpeed F d a z t-signalCurve f a t)^2 ∂P) ≤ (9+4*ballCap)*3^2*d^θ := by
  obtain ⟨q,p,h₁,hi,ho,hm,hc⟩ := hc
  obtain ⟨ha,hb⟩ := scoreTest hp hs
  have hg : Measurable (fun z => F z t) := hf.comp (measurable_id.prodMk measurable_const)
  haveI := Measure.isProbabilityMeasure_map (μ := P) hg.aemeasurable
  have hv : Measurable (fun z => (empiricalVelocity d a z-signalCurve f a t)^2) :=
    ((empiricalMeas d ha).sub measurable_const).pow_const 2
  have hj := empiricalSquareInt h₁ hi ho hm ha hb (signalCurve f a t)
  have hu := hw.empiricalMSE hp ht hd hq h₁ hi ho hm hc ha hb
  simp only [sq_abs] at hu
  exact ⟨(integrable_map_measure hv.aestronglyMeasurable hg.aemeasurable).mp hj,
    (integral_map (μ := P) hg.aemeasurable hv.aestronglyMeasurable).symm.trans_le hu⟩
end P23081
