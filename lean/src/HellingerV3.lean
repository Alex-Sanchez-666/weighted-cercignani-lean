import EnergyV3
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace P23081.V3

lemma log_mid {t : ℝ} (ht : 1 ≤ t) : 2*(t-1) ≤ (t+1)*log t := by
  let F : ℝ → ℝ := fun x => (x+1)*log x - 2*(x-1)
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt F ((1+0)*log x+(x+1)*x⁻¹ - 2*(1-0)) x := by
    exact (((hasDerivAt_id' x).add (hasDerivAt_const x (1:ℝ))).mul
      (Real.hasDerivAt_log hx.ne')).sub (((hasDerivAt_id' x).sub
        (hasDerivAt_const x (1:ℝ))).const_mul 2)
  have h : MonotoneOn F (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact (hd x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (lt_of_lt_of_le zero_lt_one (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hp := lt_of_lt_of_le zero_lt_one (show (1:ℝ) ≤ x from interior_subset hx)
      rw [(hd x hp).deriv]
      nlinarith [one_sub_inv_le_log_of_pos hp,mul_inv_cancel₀ hp.ne']
  have a := h (mem_Ici.mpr (le_refl 1)) (mem_Ici.mpr ht) ht
  simp [F] at a
  linarith

lemma log_jump_aux {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    4*(√x - √y)^2 ≤ (x-y) * log (x/y) := by
  have hx := hy.trans_le h
  have b := log_mid ((one_le_div (sqrt_pos.mpr hy)).mpr (sqrt_le_sqrt h))
  rw [log_div (by positivity) (by positivity),log_sqrt hx.le,log_sqrt hy.le] at b
  have c : 4*(√x-√y) ≤ (√x+√y)*(log x-log y) := by
    field_simp at b
    linarith
  rw [log_div hx.ne' hy.ne']
  have k := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (sqrt_le_sqrt h))
  rw [← mul_assoc _ (√x+√y),show (√x-√y)*(√x+√y) = (√x)^2-(√y)^2 by ring,sq_sqrt hx.le,sq_sqrt hy.le] at k
  linarith

lemma jump_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (4*(√x - √y)^2) ≤ jump x y := by
  unfold jump
  split_ifs with h k
  · simp [h]
  · exact le_top
  push Not at k
  rcases le_total y x with h1|h1
  · exact ENNReal.ofReal_le_ofReal (log_jump_aux (lt_of_le_of_ne hy (Ne.symm k.2)) h1)
  have u := log_jump_aux (lt_of_le_of_ne hx (Ne.symm k.1)) h1
  rw [log_div k.2 k.1] at u
  rw [log_div k.1 k.2]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

variable {d : ℕ}
def sqDiff (f : Density d) (v w σ : Vel d) :=
  (√(f v*f w) - √(f (out v w σ) * f (out v w (-σ))))^2

theorem sqrt_production (B : Kernel) {f : Density d} (hf : ∀ v, 0 ≤ f v) :
    (∫⁻ v, ∫⁻ w, ∫⁻ σ, ENNReal.ofReal (B ‖v-w‖ (angle (v-w) σ)) *
      ENNReal.ofReal (sqDiff f v w σ) ∂(volume : Measure (Vel d)).toSphere) ≤ diss B f := by
  unfold diss
  rw [mul_comm (4:ℝ≥0∞)⁻¹,← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),mul_comm _ (4:ℝ≥0∞)]
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono
  intro v
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono
  intro w
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono
  intro σ
  dsimp only
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  have h := jump_lower (mul_nonneg (hf v) (hf w))
    (mul_nonneg (hf (out v w σ)) (hf (out v w (-σ))))
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)] at h
  norm_num at h
  exact h
end P23081.V3
