import ModelCumulative
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {s u : ℝ}

def largeAngles (s : ℝ) := Ioc s⁻¹ (π/2)

lemma step_density (hs : 0 < s) (d : ℕ) (b : ℝ → ℝ) :
    (fun θ => polarWeight d b θ * countStep (s*θ)) =ᵐ[volume.restrict front]
      (largeAngles s).indicator (polarWeight d b) := by
  have hz : ∀ᵐ θ ∂volume.restrict front, θ ≠ s⁻¹ :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [ae_restrict_mem front_meas,hz] with θ ht he
  rcases lt_or_gt_of_ne he with h|h
  · rw [countStep,if_neg (mt (inv_le_iff_one_le_mul₀' hs).mpr h.not_ge),mul_zero]
    exact (indicator_of_notMem (fun (hh : θ ∈ largeAngles s) => h.asymm hh.1) _).symm
  rw [countStep,if_pos ((inv_le_iff_one_le_mul₀' hs).mp h.le),mul_one,
    indicator_of_mem (show θ ∈ largeAngles s from ⟨h,ht.2⟩)]

lemma large_inside (hs : 0 < s) : largeAngles s ⊆ front :=
  Ioc_subset_Ioc_left (inv_pos.mpr hs).le

lemma Angular.large_int (ha : Angular d b) (hs : 0 < s) :
    IntegrableOn (polarWeight d b) (largeAngles s) := by
  have hi := (polar_int_iff d ha.meas ha.nonneg _).mp (int_countStep ha.second s)
  have hh := (integrable_indicator_iff measurableSet_Ioc).mp
    (hi.congr (step_density hs d b))
  rwa [IntegrableOn,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc s⁻¹ (π/2) ⊆ front from large_inside hs)] at hh

theorem Angular.countB_int (ha : Angular d b) (hs : 0 < s) :
    countB (beta d b) s = ∫ θ in largeAngles s, polarWeight d b θ := by
  rw [countB,polar_int_eq d ha.meas ha.nonneg,integral_congr_ae (step_density hs d b),
    setIntegral_indicator (show MeasurableSet (largeAngles s) from measurableSet_Ioc),
    inter_eq_right.mpr (large_inside hs)]

theorem Angular.sumB_int (ha : Angular d b) (hs : 0 < s) :
    sumB (beta d b) s = ∫ θ in largeAngles s, polarWeight d b θ * log (s*θ) := by
  rw [sumB,polar_int_eq d ha.meas ha.nonneg]
  have he : (fun θ => polarWeight d b θ * logPart (s*θ)) =ᵐ[volume.restrict front]
      (largeAngles s).indicator (fun θ => polarWeight d b θ * log (s*θ)) := by
    filter_upwards [ae_restrict_mem front_meas] with θ ht
    by_cases h : s⁻¹ < θ
    · rw [indicator_of_mem (show θ ∈ largeAngles s from ⟨h,ht.2⟩),
        logPart,max_eq_right ((inv_le_iff_one_le_mul₀' hs).mp h.le)]
    rw [indicator_of_notMem (fun (hh : θ ∈ largeAngles s) => h hh.1),
      logPart,max_eq_left (le_of_not_gt (mt (inv_lt_iff_one_lt_mul₀' hs).mpr h)),Real.log_one,mul_zero]
  rw [integral_congr_ae he,setIntegral_indicator
    (show MeasurableSet (largeAngles s) from measurableSet_Ioc),inter_eq_right.mpr (large_inside hs)]

end P23081.V3

