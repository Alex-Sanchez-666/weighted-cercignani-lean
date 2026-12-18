import PerturbPay
import SharpPaper
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped NNReal ContDiff

lemma energy_shift_le {x y : Vel d} {z : ℝ} (h : ‖x-y‖ ≤ z) (hz : z ≤ 1) :
    |‖y‖^2-‖x‖^2| ≤ 3*(1+‖x‖)*z := by
  have hn := (norm_nonneg _).trans h
  have ht := abs_norm_sub_norm_le x y
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖y‖+‖x‖),abs_sub_comm, mul_comm (‖y‖+‖x‖)]
  exact (mul_le_mul (ht.trans h)
    (by linarith [(abs_le.mp (ht.trans h)).1,norm_nonneg x] : ‖y‖+‖x‖ ≤ 3*(1+‖x‖))
    (by positivity) hn).trans_eq (mul_comm _ _)

def marks (R : ℝ) := (ann R).indicator (fun _ => (1:ℝ))

lemma marks_nonneg (R : ℝ) (x : R3) : 0 ≤ marks R x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

lemma shell_flight {R C : ℝ} {L : ℝ≥0} (hl : LipschitzWith L (⇑plateau))
    (hc : ∀ t, |plateau t| ≤ C) {p p' : Phase 3} {r θ : ℝ} (hz : 0 < r*θ)
    (hd : ‖p.2 - p'.2‖ ≤ r*θ) (he : ‖p.1‖^2+‖p.2‖^2=‖p'.1‖^2+‖p'.2‖^2) :
    (shell plateau R p.1 - shell plateau R p'.1)^2 ≤
    unitCost r θ * ((9*(L:ℝ)^2+4*C^2) * (1+‖p.2‖)^2) := by
  rw [unitCost,← mul_pow]
  rcases le_total (r*θ) 1 with hh|hh
  · have ht := hl.dist_le_mul (‖p.1‖^2-R^2) (‖p'.1‖^2-R^2)
    rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right,
      show ‖p.1‖^2-‖p'.1‖^2 = ‖p'.2‖^2-‖p.2‖^2 by linarith [he]] at ht
    have hu := pow_le_pow_left₀ (abs_nonneg _)
      (ht.trans (mul_le_mul_of_nonneg_left (energy_shift_le hd hh) L.coe_nonneg)) 2
    rw [sq_abs] at hu
    rw [min_eq_right (by nlinarith : (r*θ)^2 ≤ 1)]
    unfold shell
    linarith only [hu,show 0 ≤ (r*θ)^2 * C^2 * (1+‖p.2‖)^2 by positivity]
  rw [min_eq_left (by nlinarith : 1 ≤ (r*θ)^2),one_mul]
  have ht := (abs_sub (shell plateau R p.1) (shell plateau R p'.1)).trans (add_le_add (hc _) (hc _))
  have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hu
  exact (hu.trans (by nlinarith [sq_nonneg (L:ℝ)] : (C+C)^2 ≤ 9*(L:ℝ)^2+4*C^2)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

end P23081.V3

