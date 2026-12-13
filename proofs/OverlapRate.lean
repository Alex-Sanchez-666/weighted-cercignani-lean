import PairExclusion
open MeasureTheory Real Set Metric Filter
namespace P23081
noncomputable def exclusionSlope := 1/(12*√π)
theorem exclusionSlopePos : 0 < exclusionSlope := by unfold exclusionSlope; positivity

theorem overlapExpansion {d : ℝ} (hd : 0 ≤ d) :
    |overlapMass d - 2*exclusionSlope*d^3| ≤ exclusionSlope/2*d^5 := by
  let c := 1/(8*π*√π)
  let S := closedBall (0:R3) d
  let F := fun y : R3 => c * exp (-(‖y‖^2/4))
  have hc : 0 < c := by unfold c; positivity
  have hm : c*volume.real S = 2*exclusionSlope*d^3 := by
    rw [Measure.real,EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hd,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
    unfold c exclusionSlope
    have := pi_pos
    field_simp
    ring
  have hi : IntegrableOn F S := by
    have hf : Continuous F := by unfold F; fun_prop
    exact hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hj : IntegrableOn (fun _ : R3 => c) S := integrableOn_const measure_closedBall_lt_top.ne
  have he : overlapMass d - 2*exclusionSlope*d^3 = ∫ y in S, F y-c := by
    rw [integral_sub hi hj,setIntegral_const,smul_eq_mul,mul_comm (volume.real S),hm,overlapFormula]
  rw [he,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := c*(d^2/4)) measure_closedBall_lt_top ?_).trans_eq ?_
  · intro y hy
    have hv : ‖y‖ ≤ d := by simpa [S,mem_closedBall] using hy
    have ha := exp_le_one_iff.mpr (show -(‖y‖^2/4) ≤ 0 by nlinarith)
    have hb := add_one_le_exp (-(‖y‖^2/4))
    rw [Real.norm_eq_abs,abs_le]
    unfold F
    constructor <;> linarith [mul_le_mul_of_nonneg_left ha hc.le,mul_le_mul_of_nonneg_left hb hc.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hc.le,
      mul_nonneg hc.le (sq_nonneg d)]
  linarith [congrArg (fun a => a*(d^2/4)) hm]
end P23081
