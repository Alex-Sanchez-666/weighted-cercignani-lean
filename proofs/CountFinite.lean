import InitialRatio
open MeasureTheory Real Filter Set
namespace P23081

theorem weightCountBound {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (n:ENNReal) * poissonWeight a n ≤ ENNReal.ofReal (exp a) * poissonWeight (2*a) n := by
  unfold poissonWeight
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ exp (-a) * (a^n / (n.factorial:ℝ)))).trans_eq ?_
  rw [← mul_assoc (exp a),← exp_add,show a + -(2*a) = -a by ring,mul_pow]
  ring

theorem countFinite {a : ℝ} (ha : 0 ≤ a) (d : ℝ) (Q : Measure R3) [IsProbabilityMeasure Q] :
    Integrable count (ensemble (hardCenters a d) Q) := by
  have ht : (∫⁻ z, ENNReal.ofReal (count z) ∂ensemble (hardCenters a d) Q) ≠ ⊤ := by
    rw [ensemble,lintegral_sum_measure]
    apply ne_of_lt
    apply lt_of_le_of_lt (b := ∑' n, (accept a d)⁻¹ *
      (ENNReal.ofReal (exp a) * poissonWeight (2*a) n))
    · apply ENNReal.tsum_le_tsum
      intro n
      rw [lintegral_map countMeas.ennreal_ofReal (sectorMeas n)]
      change (∫⁻ _ : Sector n, ENNReal.ofReal (n:ℝ) ∂(hardCenters a d n).prod (sample Q n)) ≤ _
      rw [lintegral_const,← univ_prod_univ,Measure.prod_prod,show sample Q n univ = 1 from measure_univ,
        mul_one,ENNReal.ofReal_natCast,hardCenters,Measure.smul_apply,smul_eq_mul,
        Measure.restrict_apply_univ,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (zero_le _)
      refine le_trans (mul_le_mul_of_nonneg_left (measure_mono (μ := freeCenters a n) (subset_univ _)) (zero_le _)) ?_
      simpa [freeCenters] using weightCountBound ha n
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,poissonSum (by positivity : 0 ≤ 2*a),mul_one]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (acceptBounds ha d).1.ne')
      ENNReal.ofReal_ne_top)
  have hn (z : Cloud) : 0 ≤ count z := Nat.cast_nonneg _
  simpa only [ENNReal.toReal_ofReal (hn _)] using
    integrable_toReal_of_lintegral_ne_top countMeas.ennreal_ofReal.aemeasurable ht
end P23081
