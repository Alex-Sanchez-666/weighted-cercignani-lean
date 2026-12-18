import FoldDissipation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y : ℝ}

lemma logarithm_pair (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (y-x)*log (y/x) := by
  rcases le_total x y with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (Real.log_nonneg ((one_le_div hx).mpr h))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
    (Real.log_nonpos (by positivity) ((div_le_one hx).mpr h))

lemma jump_real (hx : 0 < x) (hy : 0 < y) :
    ENNReal.ofReal (P23081.diss x y) = (4:ℝ≥0∞)⁻¹ * jump x y := by
  unfold P23081.diss jump
  by_cases h : x = y
  · simp [h]
  rw [if_neg h,if_neg (not_or.mpr ⟨hx.ne',hy.ne'⟩),log_div hy.ne' hx.ne',
    log_div hx.ne' hy.ne',show (y-x)*(log y-log x) = (x-y)*(log x-log y) by ring,
    div_eq_inv_mul,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

lemma after_plus_eq (v w σ : R3) :
    afterPlus ((v,w),‖v-w‖ • σ) = out v w σ := by
  simp only [afterPlus,out]
  module

lemma after_minus_eq (v w σ : R3) :
    afterMinus ((v,w),‖v-w‖ • σ) = out v w (-σ) := by
  simp only [afterMinus,out]
  module

end P23081.V3

