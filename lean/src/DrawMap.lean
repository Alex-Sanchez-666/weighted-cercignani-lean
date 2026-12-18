import MarginalEntropy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open InformationTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : X → Y}

lemma entropy_map_le (hf : Measurable F) :
    klDiv (P.map F) (Q.map F) ≤ klDiv P Q := by
  by_cases hk : klDiv P Q = ⊤
  · simp [hk]
  haveI := Measure.isProbabilityMeasure_map (μ := P) hf.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := Q) hf.aemeasurable
  let r := (P.map F).rnDeriv (Q.map F)
  have ha := (klDiv_ne_top_iff.mp hk).1.map hf
  let R := Q.withDensity (r ∘ F)
  haveI : IsProbabilityMeasure R := by
    constructor
    rw [show R = Q.withDensity (r ∘ F) from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (lintegral_map (show Measurable r from Measure.measurable_rnDeriv _ _) hf).symm.trans ((Measure.lintegral_rnDeriv ha).trans measure_univ)
  rw [(projectionKL (R := R) hf rfl rfl hk (finite_marginal hf hk)).2]
  exact le_add_self

lemma entropy_injection {G : Y → X} (hf : Measurable F) (hg : Measurable G)
    (he : LeftInverse G F) : klDiv (P.map F) (Q.map F) = klDiv P Q := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) hf.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := Q) hf.aemeasurable
  apply le_antisymm (entropy_map_le hf)
  have h := entropy_map_le (P := P.map F) (Q := Q.map F) hg
  rwa [Measure.map_map hg hf,Measure.map_map hg hf,he.id,Measure.map_id,Measure.map_id] at h

end P23081.V3

