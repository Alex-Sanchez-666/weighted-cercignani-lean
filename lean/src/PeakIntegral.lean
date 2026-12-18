import PeakLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {r : ℝ} {F : ℝ → ℝ}

def baseInt (d : ℕ) (F : ℝ → ℝ) := ∫ θ in front, sin θ^(d-2) * F θ

lemma peak_split (d : ℕ) (r : ℝ) (hF : Continuous F) :
    IntegrableOn (fun θ => polarWeight d (peakB d r) θ * F θ) front ∧
    (∫ θ in front, polarWeight d (peakB d r) θ * F θ) =
      baseInt d F + peakAdd d r * ∫ θ in peakI r, F θ := by
  have hi : IntegrableOn (fun θ : ℝ => sin θ^(d-2) * F θ) front :=
    (show Continuous (fun θ : ℝ => sin θ^(d-2) * F θ) by
      fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv : IntegrableOn F front := hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj := ((hv.const_mul (peakAdd d r)).indicator (peakI_meas r))
  have he : (fun θ => polarWeight d (peakB d r) θ * F θ) =
      (fun θ : ℝ => sin θ^(d-2) * F θ) +
        (peakI r).indicator (fun θ => peakAdd d r * F θ) := by
    ext θ
    rw [Pi.add_apply,peak_polar,add_mul]
    by_cases ht : θ ∈ peakI r
    · simp [ht]
    simp [ht]
  rw [he]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add' hi hj,setIntegral_indicator (peakI_meas r),
    inter_eq_right.mpr (peak_inside r),integral_const_mul]
  rfl

lemma peak_area (hr : 1 ≤ r) :
    volume.real (peakI r) = 1/(2*r) := by
  have hp := zero_lt_one.trans_le hr
  rw [peakI_eq hr,Real.volume_real_Ioo_of_le
    (div_le_div_of_nonneg_right (by norm_num) hp.le)]
  field_simp; ring

lemma peak_const (hr : 1 ≤ r) (c : ℝ) :
    (∫ _θ in peakI r, c) = 1/(2*r)*c := by
  rw [setIntegral_const,smul_eq_mul,peak_area hr]
end P23081.V3

