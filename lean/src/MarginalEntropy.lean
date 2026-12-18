import OrdinaryInformation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open InformationTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : X → Y}

lemma finite_marginal (hf : Measurable F) (hk : klDiv P Q ≠ ⊤) :
    klDiv (P.map F) (Q.map F) ≠ ⊤ := by
  let U := P.map F
  let B := Q.map F
  haveI : IsProbabilityMeasure U := Measure.isProbabilityMeasure_map hf.aemeasurable
  haveI : IsProbabilityMeasure B := Measure.isProbabilityMeasure_map hf.aemeasurable
  have ha : U ≪ B := (klDiv_ne_top_iff.mp hk).1.map hf
  let r := U.rnDeriv B
  have hm : Measurable r := Measure.measurable_rnDeriv _ _
  let R := Q.withDensity (r ∘ F)
  haveI : IsProbabilityMeasure R := by
    constructor
    rw [show R = Q.withDensity (r ∘ F) from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (lintegral_map hm hf).symm.trans ((Measure.lintegral_rnDeriv ha).trans measure_univ)
  have he : R = densityLaw Q (fun x => (r (F x)).toReal) := by
    apply withDensity_congr_ae
    filter_upwards [ae_of_ae_map hf.aemeasurable (Measure.rnDeriv_lt_top U B)] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hi := positiveLog hk (hm.comp hf).ennreal_toReal (fun _ => ENNReal.toReal_nonneg) he
  have hx : Integrable (fun y => max (llr U B y) 0) U :=
    (integrable_map_measure (hm.ennreal_toReal.log.max measurable_const).aestronglyMeasurable
      hf.aemeasurable).mpr hi
  have hj : Integrable (fun y => exp (-llr U B y)) U :=
    Measure.integrable_toReal_rnDeriv.congr (exp_neg_llr ha).symm
  apply klDiv_ne_top_iff.mpr
  refine ⟨ha,(hx.add hj).mono' hm.ennreal_toReal.log.aestronglyMeasurable ?_⟩
  filter_upwards with y
  change ‖llr U B y‖ ≤ max (llr U B y) 0 + exp (-llr U B y)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [add_one_le_exp (-llr U B y),le_max_right (llr U B y) 0],
    by linarith [le_max_left (llr U B y) 0,exp_pos (-llr U B y)]⟩

end P23081.V3

