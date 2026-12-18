import WindowGround
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν p r s θ : ℝ} {χ F L : ℝ → ℝ}

lemma AngularRate.base_low (hf : AngularRate F L) (h : Window d ν p χ)
    (hr : 0 < r) (hs : 1 ≤ s) :
    midFactor d / 18 * L s ≤ angularValue (beta d (windowB d ν p χ r)) F s := by
  have hi := (h.angular hr)
  have hc := hf.polar hi s
  rw [angular_field hi]
  apply le_trans _ (setIntegral_mono_set hc (hf.polar_nonneg hi s)
    (Eventually.of_forall (fun _ hx => mid_front hx)))
  have he : midFactor d / 18 * L s = ∫ _ in midFront, midFactor d * (L s/9) := by
    rw [setIntegral_const,midFront,Real.volume_real_Ioc,smul_eq_mul]
    norm_num; ring
  rw [he]
  apply setIntegral_mono_on (integrableOn_const (by rw [midFront,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (hc.mono_set mid_front) mid_meas
  intro θ ht
  exact mul_le_mul (h.midpoint hr ht) (by linarith [hf.floor s hs θ ht])
    (div_nonneg (hf.pos s hs).le (by norm_num)) (h.polar_positive hr (mid_front ht)).le

lemma Window.outside (h : Window d ν p χ) (hr : 0 < r)
    (ht : θ ∈ Ioc (width p r) (π/2)) :
    polarWeight d (windowB d ν p χ r) θ ≤ 1 := by
  have hi : θ ∈ front := ⟨(h.size hr).1.trans ht.1,ht.2⟩
  have hu : 1 ≤ (1+r)^p * θ := by
    rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp ht.1).le
  rw [polarWeight,windowB,h.stop _ hu,mul_zero,add_zero,one_mul]
  exact pow_le_one₀ (Real.sin_pos_of_mem_Ioo (front_sub hi)).le (Real.sin_le_one _)

lemma Window.top (h : Window d ν p χ) (hr : 0 < r) (hf : KickShape F)
    {U : ℝ} (hU : ∀ θ ∈ front, F (s*θ) ≤ U) :
    angularValue (beta d (windowB d ν p χ r)) F s ≤
      (π/2)*U + modelCost F ν s (width p r) := by
  have hi := h.angular hr
  obtain ⟨hp,hl⟩ := h.size hr
  have hd := hl.trans front_interval
  have hc := hf.polar hi s
  have hm : IntegrableOn (fun _ : ℝ => U) front := integrableOn_const (by rw [front,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have he : (π/2)*U = ∫ _ in front, U := by
    rw [setIntegral_const,front,Real.volume_real_Ioc,smul_eq_mul,sub_zero,max_eq_left (by positivity)]
  rw [angular_field hi,he,front,split_Ioc hc hp.le hd,split_Ioc hm hp.le hd,add_right_comm _ _ (modelCost _ _ _ _)]
  apply add_le_add
  · have hu := hm.mono_set (interval_front hl)
    have hs := hf.singular_int h.finite s hp.le
    rw [modelCost,← integral_add hu hs]
    apply setIntegral_mono_on (hc.mono_set (interval_front hl)) (hu.add hs) measurableSet_Ioc
    intro x hx
    have hv := interval_front hl hx
    apply le_trans (mul_le_mul_of_nonneg_right (h.majorant hr hv) (hf.nonneg _))
    rw [add_mul,one_mul]
    exact add_le_add (hU x hv) le_rfl
  have hu : Ioc (width p r) (π/2) ⊆ front := Ioc_subset_Ioc_left hp.le
  apply setIntegral_mono_on (hc.mono_set hu) (hm.mono_set hu) measurableSet_Ioc
  intro x hx
  exact (mul_le_of_le_one_left (hf.nonneg _) (h.outside hr hx)).trans (hU x (hu hx))

end P23081.V3

