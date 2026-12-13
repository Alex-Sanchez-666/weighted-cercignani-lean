import VelocityCompact
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
theorem spinTransform (D : SpinDomain →ₗ[ℝ] SpinDomain) (hdD : Function.Injective D) {S : Set SpinDomain} (hs : IsCompact S)
    {F : SpinDomain → ℝ} (hf : Continuous F) :
    (∫ p in S, F (D p)) = |(LinearMap.det D)⁻¹| * ∫ p in D '' S, F p := by
  have hd := ((LinearMap.isUnit_iff_ker_eq_bot _).mpr
    (LinearMap.ker_eq_bot.mpr hdD)).map LinearMap.det
  have hm := D.continuous_of_finiteDimensional.measurable
  have hi := (hs.image D.continuous_of_finiteDimensional).measurableSet
  have he : S.indicator (fun p => F (D p)) = (D '' S).indicator F ∘ D := by
    ext p
    have hh : D p ∈ D '' S ↔ p ∈ S := by
      change p ∈ D ⁻¹' (D '' S) ↔ p ∈ S
      rw [Set.preimage_image_eq S hdD]
    rw [Function.comp_apply]
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp,Set.indicator_of_mem (hh.mpr hp)]
    rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem (mt hh.mp hp)]
  haveI : (volume : Measure SpinDomain).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure R3).prod volume).IsAddHaarMeasure
  rw [← integral_indicator hs.measurableSet,← integral_indicator hi,he,Function.comp_def,
    ← integral_map hm.aemeasurable (hf.measurable.indicator hi).aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd.ne_zero,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
noncomputable def scatterMap (L : R3 ≃ₗᵢ[ℝ] R3) : SpinDomain →ₗ[ℝ] SpinDomain where
  toFun p := (spinAt (spinPlus L) p.1 p.2,spinAt (spinMinus L) p.1 p.2)
  map_add' := by
    intro p q
    exact Prod.ext (spinTranslate _ _ _ _ _) (spinTranslate _ _ _ _ _)
  map_smul' := by
    intro c p
    simp only [spinAt,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,← smul_sub,map_smul,smul_add,Prod.smul_mk]

theorem scatterInjective (L : R3 ≃ₗᵢ[ℝ] R3) : Function.Injective (scatterMap L) := by
  have he (p : SpinDomain) :
      (scatterMap L p).1 - (scatterMap L p).2 = L (p.1-p.2) := by
    change spinAt (spinPlus L) p.1 p.2 - spinAt (spinMinus L) p.1 p.2 = _
    simp only [spinAt,spinPlusApply,spinMinusApply]
    module
  intro p q hp
  have hh : p.1-p.2 = q.1-q.2 := L.injective (by rw [← he,← he,hp])
  have hu : p.2 + spinPlus L (p.1-p.2) = q.2 + spinPlus L (q.1-q.2) := congrArg Prod.fst hp
  rw [hh] at hu
  have hv := add_right_cancel hu
  rw [hv] at hh
  exact Prod.ext (sub_left_inj.mp hh) hv
end P23081
