import CutComparison
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s θ : ℝ} {b : ℝ → ℝ}

def sweep (y θ : ℝ) := y⁻¹ * countStep (y*θ)

lemma sweep_log (ht : θ ∈ front) (hs : 2/π ≤ s) :
    (∫ y in Ioc (2/π) s, sweep y θ) = logPart (s*θ) := by
  have hp := ht.1
  have h₀ : 0 < 2/π := by positivity
  have h₁ : 2/π ≤ 1/θ := by
    rw [div_le_div_iff₀ pi_pos hp]
    linarith [ht.2]
  have hx : (∫ y in Ioc (2/π) s, sweep y θ) =
      ∫ y in Ioc (1/θ) s, y⁻¹ := by
    rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 1/θ by simp [ae_iff]] with y hy
    by_cases h : y ∈ Ioc (1/θ) s
    · rw [indicator_of_mem (Ioc_subset_Ioc_left h₁ h),indicator_of_mem h,sweep,countStep,
        if_pos ((div_le_iff₀ hp).mp h.1.le),mul_one]
    rw [indicator_of_notMem h]
    by_cases hi : y ∈ Ioc (2/π) s
    · have h' : y < 1/θ := lt_of_le_of_ne (le_of_not_gt (fun h' => h ⟨h',hi.2⟩)) hy
      rw [indicator_of_mem hi,sweep,countStep,if_neg (not_le.mpr ((lt_div_iff₀ hp).mp h')),mul_zero]
    rw [indicator_of_notMem hi]
  rw [hx,logPart]
  rcases le_or_gt (1/θ) s with h|h
  · rw [← intervalIntegral.integral_of_le h,integral_inv_of_pos (by positivity)
      (h₀.trans_le hs),max_eq_right ((div_le_iff₀ hp).mp h),one_div,div_inv_eq_mul]
  rw [Ioc_eq_empty (not_lt.mpr h.le),setIntegral_empty,max_eq_left ((lt_div_iff₀ hp).mp h).le,Real.log_one]

lemma Angular.sweep_int (ha : Angular d b) (s : ℝ) :
    Integrable (uncurry sweep) ((volume.restrict (Ioc (2/π) s)).prod (beta d b)) := by
  have hi : Integrable (fun _ : ℝ => (2/π:ℝ)⁻¹) (volume.restrict (Ioc (2/π) s)) :=
    integrable_const _
  apply (hi.mul_prod (int_countStep ha.second s)).mono'
  · exact (measurable_fst.inv.mul (countStep_mono.measurable.comp
      (measurable_fst.mul measurable_snd))).aestronglyMeasurable
  haveI : SFinite (beta d b) := by unfold beta; infer_instance
  have hg : ∀ᵐ p ∂(volume.restrict (Ioc (2/π) s)).prod (beta d b),
      p ∈ (Ioc (2/π) s) ×ˢ front :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod front_meas)).mpr
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hy =>
        (beta_ae d b).mono fun _ hθ => ⟨hy,hθ⟩)
  filter_upwards [hg] with p hp
  obtain ⟨hy,ht⟩ := hp
  have hc : 0 < (2/π:ℝ) := by positivity
  have hh := hc.trans hy.1
  change ‖p.1⁻¹ * countStep (p.1*p.2)‖ ≤ (2/π)⁻¹ * countStep (s*p.2)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (countStep_nn _))]
  exact mul_le_mul (inv_anti₀ hc hy.1.le) (countStep_mono
    (mul_le_mul_of_nonneg_right hy.2 ht.1.le)) (countStep_nn _) (by positivity)

theorem Angular.sweep (ha : Angular d b) (hs : 2/π ≤ s) :
    sumB (beta d b) s = ∫ y in Ioc (2/π) s, countB (beta d b) y / y := by
  haveI : SFinite (beta d b) := by unfold beta; infer_instance
  have he := integral_integral_swap (f:=V3.sweep) (ha.sweep_int s)
  have hh (y : ℝ) : countB (beta d b) y / y = ∫ θ, V3.sweep y θ ∂beta d b := by
    rw [countB,div_eq_inv_mul,← integral_const_mul]; rfl
  simp_rw [hh]
  refine Eq.trans ?_ he.symm
  exact integral_congr_ae ((beta_ae d b).mono fun _ ht => (sweep_log ht hs).symm)

end P23081.V3

