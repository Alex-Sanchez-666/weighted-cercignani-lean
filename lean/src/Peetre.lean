import AngularShell
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem maxwellBound (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ y, M y * speed y ^ s ≤ B := by
  let c := √(2/π)/(4*π)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c*exp (|s|^2/2),by positivity,?_⟩
  intro y
  apply (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (speed_one y) (le_abs_self s)) (Mpos y).le).trans
  change c*exp (-(‖y‖^2/2))*_ ≤ _
  rw [rpow_def_of_pos (speed_pos y),mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply exp_le_exp.mpr
  have ht : log (speed y) ≤ ‖y‖ := by simpa [speed] using log_le_sub_one_of_pos (speed_pos y)
  nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg s),sq_nonneg (‖y‖-|s|)]

theorem peetre (x y : R3) (k : ℝ) :
    (max 1 ‖x-y‖)^k ≤ speed x^k * ((2:ℝ)^|k| * speed y^|k|) := by
  have hx := speed_pos x
  have hy := speed_pos y
  have hd : 0 < max 1 ‖x-y‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← mul_rpow (by norm_num) hy.le]
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h,← mul_rpow hx.le (by positivity)]
    apply rpow_le_rpow hd.le _ h
    unfold speed
    exact max_le (by nlinarith [norm_nonneg x,norm_nonneg y,mul_nonneg (norm_nonneg x) (norm_nonneg y)])
      (by nlinarith [norm_sub_le x y,norm_nonneg x,norm_nonneg y,mul_nonneg (norm_nonneg x) (norm_nonneg y)])
  rw [abs_of_nonpos h,rpow_neg (by positivity : 0 ≤ 2*speed y),← div_eq_mul_inv,
    ← div_rpow hx.le (by positivity)]
  apply rpow_le_rpow_of_nonpos (by positivity) _ h
  apply (div_le_iff₀ (by positivity : 0 < 2*speed y)).mpr
  have hs : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  have hb : 1 ≤ max (1:ℝ) ‖x-y‖ := le_max_left _ _
  unfold speed
  nlinarith [le_max_right (1:ℝ) ‖x-y‖,norm_nonneg y,
    mul_le_mul_of_nonneg_right hb (norm_nonneg y)]

noncomputable def singular (k : ℝ) (x : R3) := ‖x‖^k * exp (-(1:ℝ)*‖x‖^2)

theorem peetreSingular (x y : R3) (k : ℝ) :
    ‖x-y‖^k ≤ speed x^k * ((2:ℝ)^|k| * speed y^|k|) * (1+exp 1*singular k (x-y)) := by
  have hp : 0 ≤ singular k (x-y) := by unfold singular; positivity
  have hu := peetre x y k
  rcases le_total 1 ‖x-y‖ with h|h
  · rw [max_eq_right h] at hu
    apply hu.trans
    have hx := speed_pos x
    have hy := speed_pos y
    exact le_mul_of_one_le_right (by positivity) (by linarith [mul_nonneg (exp_pos 1).le hp])
  rw [max_eq_left h,one_rpow] at hu
  apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ 1+exp 1*singular k (x-y)) hu)
  unfold singular
  rw [mul_left_comm (exp 1),← exp_add]
  have he : 1 ≤ exp (1+ -1*‖x-y‖^2) := one_le_exp_iff.mpr (by nlinarith [norm_nonneg (x-y)])
  linarith [le_mul_of_one_le_right (rpow_nonneg (norm_nonneg (x-y)) k) he]
end P23081
