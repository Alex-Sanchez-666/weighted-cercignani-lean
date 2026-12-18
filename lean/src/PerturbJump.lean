import LegReversal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y m a b c e : ℝ}

lemma local_jump_real (hy : 1/4 ≤ y) (hx : y ≤ x) :
    (x-y) * log (x/y) ≤ 4 * (x-y)^2 := by
  have hp : 0 < y := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos (hp.trans_le hx) hp)
  have hu : x/y - 1 ≤ 4 * (x-y) := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  nlinarith [mul_le_mul_of_nonneg_left (ht.trans hu) (sub_nonneg.mpr hx)]

lemma scaled_jump (hm : 0 < m) (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) :
    jump (m*x) (m*y) ≤ ENNReal.ofReal (m * (4*(x-y)^2)) := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < y := by linarith
  rw [jump_supported (mul_pos hm h₁) (mul_pos hm h₂),supporting_self
    (mul_pos hm h₁) (mul_pos hm h₂),mul_div_mul_left _ _ hm.ne',← mul_sub,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hm.le
  rcases le_total y x with h|h
  · exact local_jump_real hy h
  have he := local_jump_real hx h
  rw [show y/x = (x/y)⁻¹ by rw [inv_div],Real.log_inv] at he
  linarith

lemma leg_sq (ha : a ∈ Icc (1/2:ℝ) 2) (he : e ∈ Icc (1/2:ℝ) 2) (b c : ℝ) :
    (a*b-c*e)^2 ≤ 8*((a-c)^2+(b-e)^2) := by
  have h1 : a^2 ≤ 4 := by nlinarith [ha.1,ha.2]
  have h2 : e^2 ≤ 4 := by nlinarith [he.1,he.2]
  linarith only [sq_nonneg (a*(b-e)-e*(a-c)),mul_le_mul_of_nonneg_right h1 (sq_nonneg (b-e)),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (a-c))]

end P23081.V3

