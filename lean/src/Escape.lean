import Expansion
open MeasureTheory Real Filter Set
namespace P23081

theorem otherShift (u : R3) {t : ℝ} (ht : t ∈ Ioc 0 (π/2)) (p : ℝ) :
    ‖shift u t p‖ ≤ ‖u + shift u t p‖ := by
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,ht.2],ht.2⟩)
  have he : ‖u + shift u t p‖^2 = ‖shift u t p‖^2 + ‖u‖^2*cos t := by
    rw [norm_add_sq_real]
    have hi : inner ℝ u (shift u t p) = (1/2)*(‖u‖^2*cos t-‖u‖^2) := by
      rw [shift,real_inner_smul_right,inner_sub_right,out_dot,real_inner_self_eq_norm_sq]
    rw [hi]
    ring
  nlinarith [norm_nonneg (u+shift u t p),mul_nonneg (sq_nonneg ‖u‖) hc]

theorem escape (x y : R3) {t : ℝ} (ht : t ∈ Ioc 0 (π/2)) (p : ℝ)
    {R : ℝ} (hr : 0 < R)
    (hy : R + ‖x‖ + (R + ‖x‖)/sin (t/2) < ‖y‖) :
    x ≠ y ∧ R < ‖y‖ ∧ R < ‖x + shift (x-y) t p‖ ∧ R < ‖y - shift (x-y) t p‖ := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith [ht.1])
    (by linarith [ht.1,ht.2])
  have hq := div_pos (add_pos_of_pos_of_nonneg hr (norm_nonneg x)) hs
  have hd : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by simpa using norm_sub_le x (x-y)
  have hp : R+‖x‖ < ‖x-y‖*sin (t/2) := (div_lt_iff₀ hs).mp (by linarith)
  let j := shift (x-y) t p
  have hj : R+‖x‖ < ‖j‖ := by
    have he : ‖j‖^2 = (‖x-y‖*sin (t/2))^2 := by rw [mul_pow]; exact shift_sq _ _ _
    nlinarith [norm_nonneg j,norm_nonneg x]
  have hk : ‖j‖ ≤ ‖x+j‖ + ‖x‖ := by simpa using norm_sub_le (x+j) x
  have hl : ‖x-y+j‖ ≤ ‖x‖ + ‖y-j‖ := by
    rw [show x-y+j = x-(y-j) by abel]
    exact norm_sub_le _ _
  have ho : ‖j‖ ≤ ‖x-y+j‖ := otherShift _ ht _
  refine ⟨?_,by linarith [norm_nonneg x],?_,?_⟩
  · intro he; rw [he] at hy hq; linarith
  · change R < ‖x+j‖; linarith
  · change R < ‖y-j‖; linarith

theorem largePartner {P : R3 → Prop} (h : ∀ᵐ y ∂volume, P y) (B : ℝ) :
    ∃ y, B < ‖y‖ ∧ P y := by
  have ho : IsOpen {y : R3 | B < ‖y‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨w,hw⟩ := exists_norm_eq R3 (show 0 ≤ |B|+1 by positivity)
  exact Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos volume ⟨w,show B < ‖w‖ by linarith [le_abs_self B]⟩).ne' (ae_restrict_of_ae h)
end P23081
