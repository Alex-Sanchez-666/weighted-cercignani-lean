import WindowGeometry
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

theorem velocityPower {s r b : ℝ} (hs : 0 < s) (hr : 0 < r) (hb : 0 < b)
    (h1 : r ≤ s*b) (h2 : s ≤ r*b) (k : ℝ) : r^k ≤ s^k*b^|k| := by
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h,← Real.mul_rpow hs.le hb.le]
    exact Real.rpow_le_rpow hr.le h1 h
  rw [abs_of_nonpos h,Real.rpow_neg hb.le,← div_eq_mul_inv,← Real.div_rpow hs.le hb.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀ hb).mpr h2) h

theorem velocityComparison (hr : 1 ≤ ‖x-y‖) :
    ‖x-y‖ ≤ speed x * (2*speed y) ∧ speed x ≤ ‖x-y‖*(2*speed y) := by
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hh := norm_add_le (x-y) y
  rw [sub_add_cancel] at hh
  unfold speed
  constructor <;> nlinarith [norm_sub_le x y]

noncomputable def velocityDensity (k : ℝ) (x : R3) := M x * speed x^k
noncomputable def partnerDensity (k : ℝ) (y : R3) := M y * (2*speed y)^|k|

theorem velocityDensityPos (k : ℝ) (x : R3) : 0 < velocityDensity k x :=
  mul_pos (Mpos x) (rpow_pos_of_pos (speed_pos x) _)

theorem partnerDensityPos (k : ℝ) (x : R3) : 0 < partnerDensity k x :=
  mul_pos (Mpos x) (rpow_pos_of_pos (mul_pos (by norm_num) (speed_pos x)) _)

theorem partnerIntegrable (k : ℝ) : Integrable (partnerDensity k) := by
  have he : partnerDensity k = fun x => (2:ℝ)^|k| * (M x*speed x^|k|) := by
    funext x
    unfold partnerDensity
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (speed_pos x).le]
    ring
  rw [he]
  exact (weightInt _).const_mul _

theorem windowUpper (hr : 1 ≤ R) (k : ℝ) (x y : R3) :
    windowPair k R (x,y) ≤ velocityDensity k x*partnerDensity k y := by
  have hp := Mpos x
  have hq := Mpos y
  unfold windowPair relVel
  split
  · next h =>
    have hh := velocityComparison (x := x) (y := y) (hr.trans h)
    have he := velocityPower (speed_pos x) (zero_lt_one.trans_le (hr.trans h))
      (mul_pos (by norm_num) (speed_pos y)) hh.1 hh.2 k
    exact (mul_le_mul_of_nonneg_left he (mul_nonneg hp.le hq.le)).trans_eq
      (by unfold velocityDensity partnerDensity; ring)
  exact mul_nonneg (velocityDensityPos _ _).le (partnerDensityPos _ _).le

theorem windowLower (hr : 1 ≤ R) (k : ℝ) (hx : R+1 ≤ ‖x‖) (hy : ‖y‖ ≤ 1) :
    velocityDensity k x*M y ≤ (4:ℝ)^|k| * windowPair k R (x,y) := by
  have hh := norm_add_le (x-y) y
  rw [sub_add_cancel] at hh
  have he : R ≤ ‖x-y‖ := by linarith
  have hp := Mpos x
  have hq := Mpos y
  have hc := velocityComparison (hr.trans he)
  have hi := velocityPower (zero_lt_one.trans_le (hr.trans he)) (speed_pos x)
    (mul_pos (by norm_num) (speed_pos y)) hc.2 hc.1 k
  have hb : (2*speed y)^|k| ≤ (4:ℝ)^|k| :=
    rpow_le_rpow (mul_nonneg (by norm_num) (speed_pos y).le) (by unfold speed; linarith) (abs_nonneg _)
  unfold windowPair relVel velocityDensity
  rw [if_pos he]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_left hb (by positivity))) hp.le) hq.le).trans_eq (by ring)
end P23081
