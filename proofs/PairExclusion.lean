import InformationBridge
open MeasureTheory Real Set Metric Filter
namespace P23081

noncomputable def overlapMass (d : ℝ) :=
  ∫ x, maxwellLaw.real (closedBall x d) ∂maxwellLaw

theorem maxwellSquare : (∫ x, M x ^ 2) = 1/(8*π*√π) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R3) (show (0:ℝ)<1 by norm_num)
  have he (x : R3) : M x ^ 2 = (√(2/π)/(4*π))^2*exp (-(1:ℝ)*‖x‖^2) := by
    unfold M gaussian
    rw [mul_pow,sq (exp _),← exp_add]
    ring_nf
  simp_rw [he]
  rw [integral_const_mul,h,div_pow,Real.sq_sqrt (by positivity)]
  simp only [R3,finrank_euclideanSpace_fin,Nat.cast_ofNat,div_one]
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add pi_pos,Real.rpow_one,← Real.sqrt_eq_rpow]
  have hp := pi_pos
  field_simp
  nlinarith [Real.sq_sqrt pi_pos.le]

theorem maxwellTranslate (x y : R3) :
    M x * M (x+y) = M (x+(1/2:ℝ) • y)^2 * exp (-(‖y‖^2/4)) := by
  unfold M gaussian
  rw [mul_mul_mul_comm,← exp_add,mul_pow,sq (exp _),← exp_add,mul_assoc (_^2),← exp_add]
  simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  ring_nf

theorem overlapDensity (y : R3) :
    (∫ x, M (x+y) ∂maxwellLaw) = 1/(8*π*√π) * exp (-(‖y‖^2/4)) := by
  rw [maxwellExpectation]
  simp_rw [maxwellTranslate]
  rw [integral_mul_const,integral_add_right_eq_self (fun x => M x ^ 2),maxwellSquare]

theorem maxwellOffset (x : R3) (d : ℝ) :
    maxwellLaw.real (closedBall x d) = ∫ y in closedBall (0 : R3) d, M (x+y) := by
  rw [Measure.real,maxwellLaw,withDensity_apply _ measurableSet_closedBall,
    ← ofReal_integral_eq_lintegral_ofReal maxwellInt.integrableOn
      (Eventually.of_forall fun y => (Mpos y).le),
    ENNReal.toReal_ofReal (integral_nonneg fun y => (Mpos y).le),
    ← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
    ← integral_add_left_eq_self ((closedBall x d).indicator M) x]
  apply integral_congr_ae
  filter_upwards with y
  simp [Set.indicator,mem_closedBall,dist_eq_norm]

theorem overlapFormula (d : ℝ) :
    overlapMass d = ∫ y in closedBall (0 : R3) d, 1/(8*π*√π) * exp (-(‖y‖^2/4)) := by
  let F := fun x y : R3 => M (x+y)
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F M gaussian
    fun_prop
  letI : IsFiniteMeasure (volume.restrict (closedBall (0:R3) d)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hi : Integrable (Function.uncurry F)
      (maxwellLaw.prod (volume.restrict (closedBall (0 : R3) d))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (√(2/π)/(4*π)) ?_
    filter_upwards with z
    change ‖M (z.1+z.2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (Mpos _)]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (show -(‖z.1+z.2‖^2/2) ≤ 0 by nlinarith))
  unfold overlapMass
  simp_rw [maxwellOffset]
  exact (integral_integral_swap hi).trans (integral_congr_ae (Eventually.of_forall overlapDensity))
end P23081
