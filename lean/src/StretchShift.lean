import AngularCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y z η : ℝ}

lemma stretch_shift (hx : 1 ≤ x) (hy : x ≤ y) (hη : η ≤ 2) :
    y^η - x^η ≤ y^2 - x^2 := by
  have hp := zero_lt_one.trans_le hx
  have hy' := hp.trans_le hy
  have ht : 1 ≤ y/x := (one_le_div hp).mpr hy
  have h₁ := Real.rpow_le_rpow_of_exponent_le hx hη
  have h₂ := Real.rpow_le_rpow_of_exponent_le ht hη
  rw [Real.rpow_two] at h₁ h₂
  have hv : y = x*(y/x) := (mul_div_cancel₀ y hp.ne').symm
  calc
    _ = x^η * ((y/x)^η-1) := by
      conv_lhs => lhs; rw [hv,Real.mul_rpow hp.le (by positivity)]
      ring
    _ ≤ x^η * ((y/x)^2-1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ x^2 * ((y/x)^2-1) := mul_le_mul_of_nonneg_right h₁ (by nlinarith)
    _ = y^2-x^2 := by rw [mul_sub,← mul_pow,← hv,mul_one]

def stretched (B η : ℝ) (v : Vel d) := exp (-B*(max 1 ‖v‖)^η)

lemma stretch_change {v w : Vel d} (hz : ‖v-w‖ ≤ z) (he : 0 < η) (hu : η ≤ 2) :
    (max 1 ‖w‖)^η - (max 1 ‖v‖)^η ≤ 2*(1+‖v‖)*(z+z^2) := by
  have ht := (norm_nonneg _).trans hz
  rcases le_total (max 1 ‖w‖) (max 1 ‖v‖) with h|h
  · exact (sub_nonpos.mpr (Real.rpow_le_rpow (by positivity) h he.le)).trans (by positivity)
  apply (stretch_shift (le_max_left _ _) h hu).trans
  rcases le_total ‖w‖ 1 with hl|hl
  · rw [max_eq_left hl]
    exact (sub_nonpos.mpr (pow_le_pow_left₀ zero_le_one (le_max_left _ _) 2)).trans (by positivity)
  rw [max_eq_right hl]
  exact (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg v) (le_max_right 1 _) 2)
    _).trans (jump_square hz)

end P23081.V3

