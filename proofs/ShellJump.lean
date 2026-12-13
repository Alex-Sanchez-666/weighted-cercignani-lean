import Grazing
import Invariant
open MeasureTheory Real Filter Set Topology
open scoped NNReal ContDiff
namespace P23081
noncomputable def shell (ψ : ℝ → ℝ) (R : ℝ) (x : R3) := ψ (‖x‖^2-R^2)

theorem shiftEnergy (x y j : R3) (he : ‖x+j‖^2+‖y-j‖^2 = ‖x‖^2+‖y‖^2) :
    ‖x+j‖^2-‖x‖^2 = 2*inner ℝ y j - ‖j‖^2 := by
  rw [norm_sub_sq_real] at he
  linarith

theorem smallShift (x y j : R3) (he : ‖x+j‖^2+‖y-j‖^2 = ‖x‖^2+‖y‖^2)
    {t : ℝ} (ht : 0 ≤ t) (hj : ‖j‖^2 ≤ ‖x-y‖^2*t^2/4)
    (ha : speed y*‖x-y‖*t ≤ 1) :
    |‖x+j‖^2-‖x‖^2| ≤ 2*(speed y*‖x-y‖*t) := by
  have hb : 2*‖j‖ ≤ ‖x-y‖*t := by
    nlinarith [mul_nonneg (norm_nonneg (x-y)) ht, norm_nonneg j,
      show (‖x-y‖*t)^2 = ‖x-y‖^2*t^2 by ring]
  have hc : ‖x-y‖*t ≤ 1 := by
    unfold speed at ha
    linarith [mul_nonneg (norm_nonneg y) (mul_nonneg (norm_nonneg (x-y)) ht)]
  rw [shiftEnergy x y j he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg ‖j‖)]
  unfold speed
  have hn : ‖j‖^2 ≤ ‖x-y‖*t := by nlinarith [norm_nonneg j]
  linarith [abs_real_inner_le_norm y j,mul_le_mul_of_nonneg_left hb (norm_nonneg y),
    mul_nonneg (norm_nonneg y) (mul_nonneg (norm_nonneg (x-y)) ht),mul_nonneg (norm_nonneg (x-y)) ht]

theorem shellBound {ψ : ℝ → ℝ} {L : ℝ≥0} (hl : LipschitzWith L ψ) {H : ℝ}
    (hh : ∀ r, |ψ r| ≤ H) (R : ℝ) (x y j : R3)
    (he : ‖x+j‖^2+‖y-j‖^2 = ‖x‖^2+‖y‖^2)
    {t : ℝ} (ht : 0 ≤ t) (hj : ‖j‖^2 ≤ ‖x-y‖^2*t^2/4) :
    (shell ψ R (x+j)-shell ψ R x)^2 ≤
      (4*(L:ℝ)^2+4*H^2)*min 1 ((speed y*‖x-y‖*t)^2) := by
  have hp := speed_pos y
  have hn : 0 ≤ speed y*‖x-y‖*t := by positivity
  rcases le_total (speed y*‖x-y‖*t) 1 with h|h
  · rw [min_eq_right (by nlinarith : (speed y*‖x-y‖*t)^2 ≤ 1)]
    have hd := hl.dist_le_mul (‖x+j‖^2-R^2) (‖x‖^2-R^2)
    rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right] at hd
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hd.trans
      (mul_le_mul_of_nonneg_left (smallShift x y j he ht hj h) L.coe_nonneg)) 2
    rw [sq_abs] at hu
    unfold shell
    linarith [mul_nonneg (sq_nonneg H) (sq_nonneg (speed y*‖x-y‖*t))]
  rw [min_eq_left (by nlinarith : 1 ≤ (speed y*‖x-y‖*t)^2),mul_one]
  have hu := (abs_sub (shell ψ R (x+j)) (shell ψ R x)).trans (add_le_add (hh _) (hh _))
  nlinarith [sq_abs (shell ψ R (x+j)-shell ψ R x),abs_nonneg (shell ψ R (x+j)-shell ψ R x),
    sq_nonneg (L:ℝ)]
end P23081
