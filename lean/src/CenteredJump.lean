import BathSlice
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y m t c : ℝ}

lemma jump_large (hx : 0 < x) (hy : 0 ≤ y) (hc : 0 < c) (ht : 0 ≤ t)
    (h : exp (1+c*t) * y ≤ x) :
    ENNReal.ofReal (t*x) ≤ ENNReal.ofReal (2/c) * jump x y := by
  have hu : 2 ≤ exp (1+c*t) := by linarith [add_one_le_exp (1+c*t),mul_nonneg hc.le ht]
  have he : x ≠ y := by nlinarith
  rw [jump,if_neg he]
  by_cases hz : y = 0
  · rw [if_pos (Or.inr hz),ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hp := lt_of_le_of_ne hy (Ne.symm hz)
  have ha := log_le_log (exp_pos _) ((le_div_iff₀ hp).mpr h)
  rw [log_exp] at ha
  rw [if_neg (not_or.mpr ⟨hx.ne',hz⟩),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  have hh : x ≤ 2*(x-y) := by nlinarith
  have hi : c*t ≤ log (x/y) := by linarith
  nlinarith [mul_le_mul hh hi (mul_nonneg hc.le ht) (by linarith : 0 ≤ 2*(x-y))]

lemma high_dev (hm : 0 ≤ m) (hy : 4*m ≤ y) : y ≤ 4*(√y-√m)^2 := by
  have hy' : 0 ≤ y := by linarith
  have he : 2*√m ≤ √y := by
    rw [le_sqrt (by positivity) hy',mul_pow,sq_sqrt hm]
    linarith
  nlinarith [sq_sqrt hy',sqrt_nonneg m]

def surcharge (c t : ℝ) := t * exp (1+c*t)

lemma centered_jump (hx : 0 < x) (hy : 0 ≤ y) (hm : 0 ≤ m) (hc : 0 < c) (ht : 0 ≤ t)
    (h : 4 * exp (1+c*t) * m ≤ x) :
    ENNReal.ofReal (t*x) ≤ ENNReal.ofReal (2/c) * jump x y +
      ENNReal.ofReal (surcharge c t) * 4 * ENNReal.ofReal ((√y-√m)^2) := by
  rcases le_total (exp (1+c*t)*y) x with hh|hh
  · exact le_add_right (jump_large hx hy hc ht hh)
  have hh' : 4*m ≤ y := by
    apply (mul_le_mul_iff_right₀ (exp_pos (1+c*t))).mp
    linarith
  apply le_add_left
  have he := mul_le_mul_of_nonneg_left (high_dev hm hh') (mul_nonneg ht (exp_pos (1+c*t)).le)
  rw [← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by unfold surcharge; positivity),
    ← ENNReal.ofReal_mul (by unfold surcharge; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold surcharge
  linarith [mul_le_mul_of_nonneg_left hh ht]

end P23081.V3

