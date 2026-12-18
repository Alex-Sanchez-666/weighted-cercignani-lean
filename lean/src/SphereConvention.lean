import SurfaceLaw
import RadialSplit
import LogPrefactor
import PhiCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem maxwell_three (x : R3) : maxwell x = M x := by
  have hp : 0 < M x := by unfold M gaussian; positivity
  apply (Real.log_injOn_pos (maxwell_pos _) hp)
  have he := logPrefactorEq
  unfold logPrefactor at he
  rw [M,gaussian,log_mul (by positivity : √(2/π)/(4*π) ≠ 0) (by positivity),log_exp,
    he,log_maxwell_eq]
  norm_num
  ring

lemma sphere_three_radial {F : R3 → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2) *
      ∫⁻ σ, F (r • σ.val) ∂surf 3 := by
  have hi : Measurable (fun r : ℝ => ∫⁻ σ, F (r • σ.val) ∂surf 3) := by
    apply Measurable.lintegral_prod_right' (f:=fun p : ℝ × Dir 3 => F (p.1 • p.2.val))
    exact hm.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))
  rw [radial_split (d:=3) hm, rays_int 3 hi]

theorem sphere_three {F : R3 → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ z, F z ∂surface) = ∫⁻ σ, F σ.val ∂surf 3 := by
  rw [← coneIntegral hm,sphere_three_radial (coneMeas hm)]
  let c := ∫⁻ σ, F σ.val ∂surf 3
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
    apply lintegral_congr
    intro σ
    rw [coneTest,norm_smul,unit_dir,mul_one,Real.norm_of_nonneg hp.le,indicator_of_mem h,
      inv_smul_smul₀ hp.ne',← mul_assoc,ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,one_mul]
  rw [indicator_of_notMem h]
  simp only [coneTest,norm_smul,unit_dir,mul_one,Real.norm_of_nonneg hp.le,
    indicator_of_notMem h,zero_mul,mul_zero,lintegral_zero]

end P23081.V3

