import Polar
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open MeasureTheory Set Real
namespace P23081

theorem gaussianMoment {p b : ℝ} (hp : -3 < p) (hb : 0 < b) :
    Integrable (fun u : R3 => ‖u‖^p * exp (-b*‖u‖^2)) := by
  apply (integrable_fun_norm_addHaar volume
    (f := fun r => r^p * exp (-b*r^2))).mpr
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (show -1 < 2+p by linarith)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  simp only [R3,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,rpow_add hr]
  rw [show r^(2:ℝ) = r^2 by norm_cast,mul_assoc]

theorem gaussianMajorant (x y : R3) :
    M x * M y ≤ (√(2/π)/(4*π))^2 *
        (exp (-(1/8)*‖x-y‖^2) * exp (-(1/4)*‖y‖^2)) := by
  have ht : ‖x-y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
    nlinarith [norm_sub_le x y,norm_nonneg (x-y),sq_nonneg (‖x‖-‖y‖)]
  unfold M gaussian
  rw [mul_mul_mul_comm,← sq,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply exp_le_exp.mpr
  linarith [sq_nonneg ‖x‖]

theorem gaussianPair {p : ℝ} (hp : -3 < p) :
    Integrable (fun z : R3 × R3 => M z.1 * M z.2 * ‖z.1-z.2‖^p)
      (volume.prod volume) := by
  have h₁ := gaussianMoment hp (by norm_num : (0:ℝ) < 1/8)
  have h₂ := gaussianMoment (by norm_num : (-3:ℝ) < 0) (by norm_num : (0:ℝ) < 1/4)
  simp only [rpow_zero,one_mul] at h₂
  have hi := (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (h₁.mul_prod h₂)
  apply (hi.const_mul ((√(2/π)/(4*π))^2)).mono'
  · unfold M gaussian
    fun_prop
  filter_upwards with z
  rcases z with ⟨x,y⟩
  simp only [Function.comp_apply,Real.norm_eq_abs]
  rw [abs_of_nonneg (by have hx := Mpos x; have hy := Mpos y; positivity)]
  apply (mul_le_mul_of_nonneg_right (gaussianMajorant x y) (rpow_nonneg (norm_nonneg _) p)).trans
  exact le_of_eq (by ring)

end P23081
