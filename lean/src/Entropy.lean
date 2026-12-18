import Witness
open MeasureTheory Set Real Filter Topology
namespace P23081

noncomputable def cost (s : ℝ) := (1+s)*log (1+s)
theorem sandwich {s : ℝ} (hs : 0 < 1+s) : s ≤ cost s ∧ cost s ≤ s+s^2 := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at h
  have hl := mul_le_mul_of_nonneg_left h hs.le
  rw [mul_sub,mul_inv_cancel₀ hs.ne'] at hl
  unfold cost
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hs) hs.le]

variable (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
noncomputable def W (g : ℝ → ℝ) (q ε : ℝ) := ∫ x, x^q * cost (ε*g x) ∂μ

theorem weighted (g : ℝ → ℝ) (hg : Continuous g) (hs : Function.support g ⊆ Ioo (2:ℝ) 3)
    (q ε : ℝ) (he : ∀ x, 0 < 1 + ε*g x) :
    ε * (∫ x, x^q * g x ∂μ) ≤ W μ g q ε ∧
    W μ g q ε ≤ ε * (∫ x, x^q * g x ∂μ) + ε^2 * (∫ x, x^q * g x ^ 2 ∂μ) := by
  have hi (f : ℝ → ℝ) (hf : Continuous (fun x => f (g x))) (hf0 : f 0 = 0) :
      Integrable (fun x => x^q * f (g x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : 0 < x
      · exact (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).mul hf.continuousAt
      have hz : (fun t : ℝ => t^q * f (g t)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show x < 2 by linarith)] with t ht
        have ht' : g t = 0 := by
          by_contra h
          exact (hs h).1.not_gt ht
        simp [ht',hf0]
      exact continuousAt_const.congr hz.symm
    · apply HasCompactSupport.intro (isCompact_Icc (a := (2:ℝ)) (b := 3))
      intro x hx
      have hz : g x = 0 := by
        by_contra h
        exact hx (Ioo_subset_Icc_self (hs h))
      simp [hz,hf0]
  have hw : Integrable (fun x => x^q * cost (ε*g x)) μ := by
    apply hi (fun t => cost (ε*t)) _ (by simp [cost])
    have hp : Continuous (fun x => 1 + ε*g x) := continuous_const.add (continuous_const.mul hg)
    exact hp.mul (hp.log fun x => (he x).ne')
  have h1 := hi id hg rfl
  have h2 := hi (fun t => t^2) (hg.pow 2) (by norm_num)
  simp only [id_eq] at h1
  unfold W
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h1.const_mul ε) (h2.const_mul (ε^2))]
  constructor
  · apply integral_mono (h1.const_mul ε) hw
    intro x
    by_cases hx : g x = 0
    · simp [hx,cost]
    have hp := Real.rpow_pos_of_pos (show 0 < x by linarith [(hs hx).1]) q
    dsimp
    nlinarith [mul_le_mul_of_nonneg_left (sandwich (he x)).1 hp.le]
  · apply integral_mono hw ((h1.const_mul ε).add (h2.const_mul (ε^2)))
    intro x
    by_cases hx : g x = 0
    · simp [hx,cost]
    have hp := Real.rpow_pos_of_pos (show 0 < x by linarith [(hs hx).1]) q
    dsimp
    nlinarith [mul_le_mul_of_nonneg_left (sandwich (he x)).2 hp.le]
end P23081
