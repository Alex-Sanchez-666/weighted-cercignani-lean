import CutoffReduction
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def singularAngle (ν t : ℝ) :=
  |min t (π-t)|^(-1-ν)/(2*|sin t|)

theorem singularFold (ν : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 (π/2)) :
    folded (singularAngle ν) t = t^(-1-ν) := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos])
  have he : t ≤ π-t := by linarith [ht.2]
  rw [folded,singularAngle,singularAngle,sub_sub_cancel,min_eq_left he,min_eq_right he,
    abs_of_pos ht.1,sin_pi_sub,abs_of_pos hs]
  field_simp
  ring

theorem singularMoment (ν : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 (π/2)) :
    t^2*folded (singularAngle ν) t = t^(1-ν) := by
  rw [singularFold ν ht,show t^2 = t^(2:ℝ) by norm_cast,← rpow_add ht.1]
  congr 1
  ring

theorem powerMomentInt {ν : ℝ} (hν : ν < 2) :
    IntegrableOn (fun t : ℝ => t^(1-ν)) (Ioc 0 (π/2)) := by
  apply (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun t : ℝ => t^(1-ν))).mpr
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by positivity : 0 < π/2)).mpr (by linarith)

theorem powerMomentPos {ν : ℝ} (hν : ν < 2) :
    0 < ∫ t in Ioc (0:ℝ) (π/2), t^(1-ν) := by
  have hp (t : ℝ) (ht : t ∈ Ioc 0 (π/2)) := rpow_pos_of_pos ht.1 (1-ν)
  have hh : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (π/2)), 0 ≤ t^(1-ν) :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => (hp t ht).le)
  apply (integral_pos_iff_support_of_nonneg_ae hh (powerMomentInt hν)).mpr
  rw [Measure.restrict_apply' measurableSet_Ioc]
  have he : Ioc (0:ℝ) (π/2) ⊆ Function.support (fun t : ℝ => t^(1-ν)) :=
    fun t ht => (hp t ht).ne'
  rw [inter_eq_self_of_subset_right he,Real.volume_Ioc,sub_zero]
  exact ENNReal.ofReal_pos.mpr (by positivity)

noncomputable def powerKernel (γ ν : ℝ) (hγ : -3 < γ) (hν : ν < 2) : Kernel where
  γ := γ
  soft := hγ
  b := singularAngle ν
  meas := by unfold singularAngle; fun_prop
  pos := by intros; unfold singularAngle; positivity
  angular := (powerMomentInt hν).congr_fun (fun t ht => (singularMoment ν ht).symm) measurableSet_Ioc
  active := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (show EqOn (fun t : ℝ => t^2*folded (singularAngle ν) t) (fun t => t^(1-ν))
        (Ioc 0 (π/2)) from fun _ ht => singularMoment ν ht)]
    exact powerMomentPos hν
end P23081
