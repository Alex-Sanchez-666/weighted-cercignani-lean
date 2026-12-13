import ImpactSurface
open MeasureTheory Real Set Filter
namespace P23081

theorem normalNonzero {u : R3} (hu : u ≠ 0) {a : ℝ} (ha : a ∈ Ioc 0 π)
    (hx : a ≠ π/2) (b : ℝ) :
    inner ℝ u (impactFrame u (sphereDir a b)) ≠ 0 := by
  change inner ℝ u (reflectIso _ _) ≠ 0
  rw [frameDot]
  apply mul_ne_zero (norm_ne_zero_iff.mpr hu)
  rcases lt_or_gt_of_ne hx with h|h
  · exact (cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],h⟩).ne'
  exact (cos_neg_of_pi_div_two_lt_of_lt h (by linarith [ha.2,pi_pos])).ne

theorem equatorNull {u : R3} (hu : u ≠ 0) : ∀ᵐ y ∂surface, inner ℝ u y ≠ 0 := by
  let E := {y : R3 | inner ℝ u y = 0}
  have hm : MeasurableSet E := (isClosed_eq (show Continuous (fun y : R3 => inner ℝ u y)
    by fun_prop) continuous_const).measurableSet
  let H := E.indicator (fun _ => (1:ENNReal))
  have hh : Measurable H := measurable_const.indicator hm
  have he : (∫⁻ y, H y ∂surface) = 0 := by
    rw [← surfaceIso (impactFrame u) hh,surfaceFormula (F := fun y => H (impactFrame u y))
      (hh.comp (impactFrame u).continuous.measurable)]
    rw [← lintegral_zero (μ := volume.restrict (Ioc (0:ℝ) π))]
    apply lintegral_congr_ae
    have hne : ∀ᵐ a : ℝ, a ≠ π/2 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hne] with a ha hx
    have hz (b : ℝ) : H (impactFrame u (sphereDir a b)) = 0 :=
      indicator_of_notMem (show impactFrame u (sphereDir a b) ∉ E from normalNonzero hu ha hx b) _
    simp [hz]
  simp only [H,lintegral_indicator hm,lintegral_const,Measure.restrict_apply_univ,one_mul] at he
  simpa only [ae_iff,ne_eq,not_not] using he

theorem capEven {u : R3} (hu : u ≠ 0) {F : R3 → ENNReal} (hm : Measurable F)
    (he : ∀ y, F (-y) = F y) :
    (∫⁻ y, F y ∂surface) = 2 * ∫⁻ y in forwardCap u, F y ∂surface := by
  let G := (forwardCap u).indicator F
  have hg : Measurable G := hm.indicator (forwardMeas u)
  have hh : F =ᵐ[surface] fun y => G y + G (-y) := by
    filter_upwards [equatorNull hu] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · simp [G,forwardCap,inner_neg_right,he,not_le.mpr h,h.le]
    · simp [G,forwardCap,inner_neg_right,not_le.mpr h,h.le]
  rw [lintegral_congr_ae hh,lintegral_add_left hg,surfaceNeg hg,two_mul,
    ← lintegral_indicator (forwardMeas u)]
end P23081
