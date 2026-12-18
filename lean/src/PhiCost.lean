import SpikeBound
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma phi_below {x : ℝ} (hx : 0 ≤ x) : phi x ≤ (x-1)^2 := by
  rcases hx.eq_or_lt with h|h
  · norm_num [phi,← h]
  unfold phi
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hx]

lemma phi_moderate {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 4) :
    phi x ≤ 9 * (√x - 1)^2 := by
  refine (phi_below hx).trans ?_
  have hs := Real.sq_sqrt hx
  have ht : (√x + 1)^2 ≤ 9 := by nlinarith [Real.sqrt_nonneg x]
  rw [show x - 1 = (√x + 1)*(√x - 1) by nlinarith, mul_pow]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

lemma moderate_mx {x m : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hu : x/m ≤ 4) :
    m*phi (x/m) ≤ 9 * (√x - √m)^2 := by
  refine (mul_le_mul_of_nonneg_left (phi_moderate (by positivity) hu) hm.le).trans ?_
  rw [mul_left_comm,Real.sqrt_div hx,div_sub_one (Real.sqrt_pos.mpr hm).ne',
    div_pow,Real.sq_sqrt hm.le,mul_div_cancel₀ _ hm.ne']

lemma high_mx {x m : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hu : 4 < x/m) :
    m*phi (x/m) ≤ x*log (x/m) ∧ x ≤ 4 * (√x - √m)^2 := by
  have hh := (lt_div_iff₀ hm).mp hu
  constructor
  · rw [phi,mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ hm.ne']
    linarith
  have hw : 2*√m ≤ √x := by
    nlinarith [Real.sq_sqrt hm.le,Real.sq_sqrt hx,Real.sqrt_nonneg m,Real.sqrt_nonneg x]
  nlinarith [Real.sq_sqrt hx,mul_nonneg (sub_nonneg.mpr hw)
    (show 0 ≤ 3*√x - 2*√m by linarith [Real.sqrt_nonneg x])]

lemma log_maxwell_eq (v : Vel d) :
    log (maxwell v) = -(d:ℝ)/2 * log (2*π) + (-‖v‖^2/2) := by
  rw [maxwell,log_mul (by positivity) (by positivity),log_exp,Real.log_rpow (by positivity)]

end P23081.V3

