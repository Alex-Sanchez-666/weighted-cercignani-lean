import KernelFold
open MeasureTheory Real Set Filter
namespace P23081
variable {H : SpherePhase → ℝ}

theorem kernelPositivePart (K : Kernel) (hm : Measurable H)
    (he : ∀ p w, H (p,-w) = H (p,w)) (hz : ∀ x, H ((x,x),0) = 0) :
    (∫⁻ z, ENNReal.ofReal (sphereKernel K H z) ∂sphereBase) =
      ∫⁻ z, ENNReal.ofReal (reducedKernel K H z) ∂base := by
  rw [sphereBase,base,lintegral_prod _ (sphereKernelMeas K hm).ennreal_ofReal.aemeasurable,
    lintegral_prod _ (reducedKernelMeas K hm).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  rintro ⟨x,y⟩
  exact weightedAngular K (x-y) (H := fun w => H ((x,y),w))
    (hm.comp (measurable_const.prodMk measurable_id)) (he _) (fun h => by
      obtain rfl := sub_eq_zero.mp h
      exact hz _)

theorem kernelIntegrable (K : Kernel) (hm : Measurable H)
    (he : ∀ p w, H (p,-w) = H (p,w)) (hz : ∀ x, H ((x,x),0) = 0) :
    Integrable (sphereKernel K H) sphereBase ↔ Integrable (reducedKernel K H) base := by
  have hp := kernelPositivePart K hm he hz
  have hn := kernelPositivePart K hm.neg (fun p w => by simp [he]) (fun x => by simp [hz])
  simp only [sphereKernel,reducedKernel,mul_neg] at hn
  have h1 := (sphereKernelMeas K hm).aestronglyMeasurable (μ := sphereBase)
  have h2 := (reducedKernelMeas K hm).aestronglyMeasurable (μ := base)
  have hi (x : ℝ) : ENNReal.ofReal ‖x‖ = ENNReal.ofReal x + ENNReal.ofReal (-x) := by
    rw [Real.norm_eq_abs]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),add_zero]
    rw [abs_of_nonpos h,ENNReal.ofReal_eq_zero.mpr h,zero_add]
  simp only [Integrable,h1,h2,true_and,hasFiniteIntegral_iff_norm,hi]
  rw [lintegral_add_left (sphereKernelMeas K hm).ennreal_ofReal,
    lintegral_add_left (reducedKernelMeas K hm).ennreal_ofReal,hp]
  unfold sphereKernel reducedKernel at *
  rw [hn]

theorem kernelIntegral (K : Kernel) (hm : Measurable H)
    (he : ∀ p w, H (p,-w) = H (p,w)) (hz : ∀ x, H ((x,x),0) = 0) :
    (∫ z, sphereKernel K H z ∂sphereBase) = ∫ z, reducedKernel K H z ∂base := by
  by_cases h : Integrable (reducedKernel K H) base
  swap
  · rw [integral_undef h,integral_undef (mt (kernelIntegrable K hm he hz).mp h)]
  have hn := kernelPositivePart K hm.neg (fun p w => by simp [he]) (fun x => by simp [hz])
  simp only [sphereKernel,reducedKernel,mul_neg] at hn
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ((kernelIntegrable K hm he hz).mpr h),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h,kernelPositivePart K hm he hz]
  simp only [sphereKernel,reducedKernel,hn]
end P23081
