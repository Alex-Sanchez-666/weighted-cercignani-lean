import MaxwellLaw
import Necessary
open MeasureTheory Real Filter Set
namespace P23081

noncomputable def preparation (p : R3 → ℝ) :=
  maxwellLaw.withDensity (fun v => ENNReal.ofReal (p v))

variable {p : R3 → ℝ} {m L : ℝ}

theorem ratioIntegrable (hp : RatioClass m L p) : Integrable p maxwellLaw := by
  apply Integrable.of_bound hp.smooth.continuous.measurable.aestronglyMeasurable L
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (hp.lower.trans_le (hp.bounds x).1)]
  exact (hp.bounds x).2

theorem preparationProb (hp : RatioClass m L p) (hm : (∫ x, M x * (p x-1)) = 0) :
    IsProbabilityMeasure (preparation p) := by
  have he : (∫ x, p x ∂maxwellLaw) = 1 := by
    rw [← maxwellExpectation (fun x => p x-1)] at hm
    rw [integral_sub (ratioIntegrable hp) (integrable_const _)] at hm
    simpa using sub_eq_zero.mp hm
  constructor
  rw [preparation,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (ratioIntegrable hp)
      (Eventually.of_forall fun x => hp.lower.le.trans (hp.bounds x).1),he,ENNReal.ofReal_one]

theorem logBound (hp : RatioClass m L p) (x : R3) :
    |log (p x)| ≤ |log m| + |log L| := by
  have hl := Real.log_le_log hp.lower (hp.bounds x).1
  have hu := Real.log_le_log (hp.lower.trans_le (hp.bounds x).1) (hp.bounds x).2
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log m),abs_nonneg (log L)],
    by linarith [le_abs_self (log L),abs_nonneg (log m)]⟩

theorem prepEntropy (hp : RatioClass m L p) (hm : (∫ x, M x * (p x-1)) = 0) :
    (∫ x, log (p x) ∂preparation p) = E 0 p := by
  have ht := hp.smooth.continuous.measurable
  have hi := ratioIntegrable hp
  have hj : Integrable (fun x => p x * log (p x)) maxwellLaw := by
    apply Integrable.of_bound (ht.mul ht.log).aestronglyMeasurable (L*(|log m|+|log L|))
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hp.lower.trans_le (hp.bounds x).1)]
    exact mul_le_mul (hp.bounds x).2 (logBound hp x) (abs_nonneg _) (zero_le_one.trans hp.high.le)
  rw [preparation,integral_withDensity_eq_integral_toReal_smul ht.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp.lower.le.trans (hp.bounds _).1),smul_eq_mul]
  rw [← maxwellExpectation (fun x => p x-1)] at hm
  unfold E
  simp only [Real.rpow_zero,mul_one]
  rw [← maxwellExpectation (fun x => Phi (p x))]
  simp_rw [show ∀ x, Phi (p x) = p x * log (p x) - (p x-1) by intro x; unfold Phi; ring]
  rw [integral_sub hj (show Integrable (fun x => p x-1) maxwellLaw from hi.sub (integrable_const _)),hm,sub_zero]
end P23081
