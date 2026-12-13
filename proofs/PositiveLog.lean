import PoolingKL
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {X : Type*} [MeasurableSpace X] {U B G : Measure X}
    [IsProbabilityMeasure U] [IsProbabilityMeasure B] [IsProbabilityMeasure G]
    {w : X → ℝ}

omit [IsProbabilityMeasure B] in
theorem weightIntegral (hm : Measurable w) (hn : ∀ x, 0 ≤ w x) (hb : G = densityLaw B w) :
    Integrable w B := by
  have he : (∫⁻ x, ENNReal.ofReal (w x) ∂B) ≠ ⊤ := by
    have hh := measure_ne_top G univ
    rw [hb,densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
    exact hh
  simpa only [ENNReal.toReal_ofReal (hn _)] using
    integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable he

theorem positiveLog (hf : klDiv U B ≠ ⊤) (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hb : G = densityLaw B w) : Integrable (fun x => max (log (w x)) 0) U := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hf
  let r := fun x => (U.rnDeriv B x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv U B).ennreal_toReal
  have hp : ∀ᵐ x ∂U, 0 < r x := by
    filter_upwards [Measure.rnDeriv_pos ha,ha.ae_le (Measure.rnDeriv_lt_top U B)] with x hx hy
    exact ENNReal.toReal_pos hx.ne' hy.ne
  have hj : Integrable (fun x => w x/r x) U := by
    suffices hv : Integrable (fun x => w x/r x) (B.withDensity (U.rnDeriv B)) by
      rwa [Measure.withDensity_rnDeriv_eq _ _ ha] at hv
    rw [integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv U B)
      (Measure.rnDeriv_lt_top U B)]
    apply (weightIntegral hm hn hb).mono' (hr.mul (hm.div hr)).aestronglyMeasurable
    filter_upwards with x
    change ‖r x * (w x/r x)‖ ≤ w x
    by_cases hx : r x = 0
    · simpa [hx] using hn x
    rw [mul_div_cancel₀ _ hx,Real.norm_eq_abs,abs_of_nonneg (hn x)]
  apply (hi.abs.add hj).mono' (hm.log.max measurable_const).aestronglyMeasurable
  filter_upwards [hp] with x hx
  change ‖max (log (w x)) 0‖ ≤ |log (r x)| + w x/r x
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  have ht := add_nonneg (abs_nonneg (log (r x))) (div_nonneg (hn x) hx.le)
  refine max_le ?_ ht
  rcases (hn x).eq_or_lt with he|he
  · simpa only [← he,log_zero] using ht
  have hs := log_le_sub_one_of_pos (div_pos he hx)
  rw [log_div he.ne' hx.ne'] at hs
  linarith [le_abs_self (log (r x))]
end P23081
