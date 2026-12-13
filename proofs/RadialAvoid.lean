import SweepNull
open MeasureTheory Real Set Filter
namespace P23081

theorem radialAvoid {P : R3 → Prop} (h : ∀ᵐ v : R3, P v) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ n ∂surface, P (r • n) := by
  let S := {v | ¬ P v}
  let E := toMeasurable volume S
  let F := E.indicator (fun _ => (1:ENNReal))
  have hm : Measurable F := measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hz : (∫⁻ v, F v) = 0 := by
    rw [lintegral_indicator (measurableSet_toMeasurable _ _),setLIntegral_const,one_mul,
      measure_toMeasurable]
    exact ae_iff.mp h
  have hi : Measurable (fun r : ℝ => ∫⁻ n, F (r • n) ∂surface) :=
    Measurable.lintegral_prod_right (hm.comp (measurable_fst.smul measurable_snd))
  rw [sphereRadial hm,lintegral_eq_zero_iff ((show Measurable (fun r : ℝ => r^2) by fun_prop).ennreal_ofReal.mul hi)] at hz
  have hn : (volume : Measure ℝ) (Ioi 0) ≠ 0 := by simp
  haveI : NeZero (volume.restrict (Ioi (0:ℝ))) := ⟨by
    intro he; apply hn; rw [← Measure.restrict_apply_univ,he]; rfl⟩
  obtain ⟨r,hr,he⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))).and hz).exists
  have hp : 0 < r := hr
  have hu : (∫⁻ n, F (r • n) ∂surface) = 0 :=
    (mul_eq_zero.mp he).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨r,hp,?_⟩
  filter_upwards [(lintegral_eq_zero_iff (show Measurable (fun n : R3 => F (r • n)) by fun_prop)).mp hu] with n hh
  by_contra hbad
  have ha : r • n ∈ E := subset_toMeasurable volume S hbad
  change F (r • n) = 0 at hh
  simp [F,ha] at hh
end P23081
