import SpinCompact
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Metric Topology

theorem mixesZero : Mixes 0 := fun _ h => h.symm

theorem plusInjective : Function.Injective (spinPlus spinZ) := by
  intro x y he
  have h : spinMinus spinZ (x-y) = x-y := by
    have hh : spinPlus spinZ (x-y) = 0 := by rw [map_sub,he,sub_self]
    have hu : spinMinus spinZ (x-y)+spinPlus spinZ (x-y) = x-y := by
      rw [spinMinusApply,spinPlusApply]; module
    rwa [hh,add_zero] at hu
  exact sub_eq_zero.mp (mixesMinus _ h)

noncomputable def doubleMap : SpinDomain →ₗ[ℝ] SpinDomain where
  toFun p := (spinAt (spinPlus spinZ) p.1 p.2,p.2)
  map_add' := by
    intro p q
    exact Prod.ext (spinTranslate _ _ _ _ _) rfl
  map_smul' := by
    intro c p
    simp only [spinAt,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,← smul_sub,map_smul,smul_add,Prod.smul_mk]

theorem doubleInjective : Function.Injective doubleMap := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  change (spinAt (spinPlus spinZ) x y,y) = (spinAt (spinPlus spinZ) u v,v) at he
  obtain ⟨ha,rfl⟩ := Prod.mk.inj he
  have hh : x-y = u-y := plusInjective (add_left_cancel ha)
  exact Prod.ext (sub_left_inj.mp hh) rfl

theorem doubleOff {p : SpinDomain} (hp : p.1 ≠ p.2) : (doubleMap p).1 ≠ (doubleMap p).2 := by
  intro he
  change p.2 + spinPlus spinZ (p.1-p.2) = p.2 at he
  have hh := add_left_cancel (he.trans (add_zero _).symm)
  exact hp (sub_eq_zero.mp (plusInjective (hh.trans (map_zero _).symm)))

noncomputable def doubleJac := |(LinearMap.det doubleMap)⁻¹|

theorem doubleIntegral {S : Set SpinDomain} (hs : IsCompact S)
    {F : SpinDomain → ℝ} (hf : Continuous F) :
    (∫ p in S, F (doubleMap p)) = doubleJac * ∫ p in doubleMap '' S, F p := by
  have hd := ((LinearMap.isUnit_iff_ker_eq_bot _).mpr
    (LinearMap.ker_eq_bot.mpr doubleInjective)).map LinearMap.det
  have hm := doubleMap.continuous_of_finiteDimensional.measurable
  have hi := (hs.image doubleMap.continuous_of_finiteDimensional).measurableSet
  have he : S.indicator (fun p => F (doubleMap p)) = (doubleMap '' S).indicator F ∘ doubleMap := by
    ext p
    have hh : doubleMap p ∈ doubleMap '' S ↔ p ∈ S := by
      change p ∈ doubleMap ⁻¹' (doubleMap '' S) ↔ p ∈ S
      rw [Set.preimage_image_eq S doubleInjective]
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
  rfl
end P23081
