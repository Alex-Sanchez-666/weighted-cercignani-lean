import WindowTransfer
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

open Metric Topology

theorem unitFractionPos : 0 < unitFraction := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (Mpos x).le) maxwellInt.integrableOn).mpr
  exact lt_of_lt_of_le (measure_closedBall_pos volume (0:R3) zero_lt_one)
    (measure_mono fun x hx => ⟨(Mpos x).ne',hx⟩)

theorem partnerTailLimit (k : ℝ) : Tendsto
    (fun n : ℕ => ∫ y in outerSpeed (n:ℝ), partnerDensity k y) atTop (𝓝 0) := by
  let F := fun n : ℕ => (outerSpeed (n:ℝ)).indicator (partnerDensity k)
  have hf (n : ℕ) : Integrable (F n) := (partnerIntegrable k).indicator (outerMeas _)
  have hh (n : ℕ) : ∀ᵐ y, ‖F n y‖ ≤ partnerDensity k y := by
    filter_upwards with y
    by_cases h : y ∈ outerSpeed (n:ℝ)
    · simp [F,h,Real.norm_eq_abs,abs_of_pos (partnerDensityPos k y)]
    simp [F,h,(partnerDensityPos k y).le]
  have ht : ∀ᵐ y, Tendsto (fun n => F n y) atTop (𝓝 ((fun _ : R3 => (0:ℝ)) y)) := by
    filter_upwards with y
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖y‖)] with n hn
    exact (indicator_of_notMem (show y ∉ outerSpeed (n:ℝ) from not_le.mpr hn) _).symm
  have he := tendsto_integral_of_dominated_convergence (partnerDensity k)
    (fun n => (hf n).aestronglyMeasurable) (partnerIntegrable k) hh ht
  simpa only [F,integral_indicator (outerMeas _),integral_zero] using he

theorem partnerSmall (k : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ (4:ℝ)^|k| * 8 * (∫ y in outerSpeed (H-1), partnerDensity k y) ≤
      unitFraction/2 := by
  have hh := (partnerTailLimit k).const_mul ((4:ℝ)^|k| * 8)
  rw [mul_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (eventually_lt_nhds (half_pos unitFractionPos))).exists
  exact ⟨n+1,by simp,by rw [add_sub_cancel_right]; exact hn.le⟩
end P23081
