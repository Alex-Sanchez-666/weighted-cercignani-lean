import SphericalVolume
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def fullAngles := (volume.restrict (Ioc (0:ℝ) π)).prod
  (volume.restrict (Ioc (0:ℝ) (2*π)))
noncomputable def surface : Measure R3 :=
  (fullAngles.withDensity (fun a => ENNReal.ofReal (sin a.1))).map (fun a => sphereDir a.1 a.2)

theorem surfaceFormula {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ z, F z ∂surface) =
    ∫⁻ a in Ioc 0 π, ∫⁻ b in Ioc 0 (2*π), ENNReal.ofReal (sin a)*F (sphereDir a b) := by
  have he : Measurable (fun a : ℝ × ℝ => F (sphereDir a.1 a.2)) := hm.comp sphere_cont.measurable
  rw [surface,lintegral_map hm sphere_cont.measurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_fst.sin.ennreal_ofReal he]
  unfold fullAngles
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ ((measurable_fst.sin.ennreal_ofReal).mul he).aemeasurable]

theorem sphereUnit (a b : ℝ) : ‖sphereDir a b‖ = 1 := by
  nlinarith [sphere_sq a b,norm_nonneg (sphereDir a b)]

theorem surfaceUnit : ∀ᵐ z ∂surface, ‖z‖ = 1 := by
  apply ae_map_iff (sphere_cont.measurable.aemeasurable) (isClosed_eq continuous_norm continuous_const).measurableSet |>.mpr
  exact Eventually.of_forall fun a => sphereUnit _ _

theorem sphereRadial {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2) *
      ∫⁻ u, F (r • u) ∂surface := by
  rw [sphereVolume hm]
  apply lintegral_congr
  intro r
  rw [surfaceFormula (F := fun u => F (r • u)) (by fun_prop)]

noncomputable def coneTest (F : R3 → ENNReal) (z : R3) :=
  (Ioc (0:ℝ) 1).indicator (fun r => (ENNReal.ofReal (r^2))⁻¹) ‖z‖ * F (‖z‖⁻¹ • z)

theorem coneMeas {F : R3 → ENNReal} (hm : Measurable F) : Measurable (coneTest F) := by
  unfold coneTest
  apply Measurable.mul
  · exact (Measurable.indicator (by fun_prop) measurableSet_Ioc).comp measurable_id.norm
  fun_prop

theorem coneIntegral {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ z, coneTest F z) = ∫⁻ u, F u ∂surface := by
  rw [sphereRadial (coneMeas hm)]
  let c := ∫⁻ u, F u ∂surface
  have hh : (∫⁻ r in Ioi (0:ℝ), (Ioc (0:ℝ) 1).indicator (fun _ => c) r) = c := by
    rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,setLIntegral_const,volume_Ioc]
    simp
  refine Eq.trans ?_ hh
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < r := hr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases h : r ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem h]
    apply lintegral_congr_ae
    filter_upwards [surfaceUnit] with u hu
    rw [coneTest,norm_smul,hu,mul_one,Real.norm_of_nonneg hp.le,indicator_of_mem h,
      inv_smul_smul₀ hp.ne',← mul_assoc,ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,one_mul]
  rw [indicator_of_notMem h]
  rw [← lintegral_zero (μ := surface)]
  apply lintegral_congr_ae
  filter_upwards [surfaceUnit] with u hu
  rw [coneTest,norm_smul,hu,mul_one,Real.norm_of_nonneg hp.le,indicator_of_notMem h,zero_mul,mul_zero]
end P23081
