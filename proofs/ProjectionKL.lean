import ReferenceKL
open MeasureTheory InformationTheory Set Filter Real
namespace P23081
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q R : Measure X} {A B : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    [IsProbabilityMeasure A] [IsProbabilityMeasure B]

theorem projectionKL {N : X → Y} (hm : Measurable N) (ha : P.map N = A)
    (hr : R = Q.withDensity (A.rnDeriv B ∘ N))
    (hf : klDiv P Q ≠ ⊤) (hg : klDiv A B ≠ ⊤) :
    klDiv P R ≠ ⊤ ∧ klDiv P Q = klDiv P R + klDiv A B := by
  obtain ⟨hac,hi⟩ := klDiv_ne_top_iff.mp hg
  have hw := (Measure.measurable_rnDeriv A B).comp hm
  have hp := (klDiv_ne_top_iff.mp hf).1
  have hb : R ≪ Q := hr ▸ withDensity_absolutelyContinuous _ _
  have hc : P ≪ R := by
    rw [hr,changeAC hw hp]
    have hx := Measure.rnDeriv_pos hac
    have hy : ∀ᵐ y ∂P.map N, 0 < A.rnDeriv B y := by rwa [ha]
    exact (ae_of_ae_map hm.aemeasurable hy).mono fun _ h => h.ne'
  have he : llr R Q =ᵐ[P] (llr A B) ∘ N := by
    have hd : R.rnDeriv Q =ᵐ[Q] A.rnDeriv B ∘ N := by
      rw [hr]
      exact Measure.rnDeriv_withDensity _ hw
    filter_upwards [hp.ae_eq hd] with x hx
    simp [llr,hx]
  have hj : Measurable (llr A B) := (Measure.measurable_rnDeriv A B).ennreal_toReal.log
  have ht : Integrable (llr R Q) P := by
    apply Integrable.congr _ he.symm
    rw [← integrable_map_measure hj.aestronglyMeasurable hm.aemeasurable,ha]
    exact hi
  have hk := (changeFinite hc hb hf).mpr ht
  refine ⟨hk,(ENNReal.toReal_eq_toReal hf (ENNReal.add_ne_top.mpr ⟨hk,hg⟩)).mp ?_⟩
  rw [changeKL hc hb hf ht,integral_congr_ae he]
  simp only [Function.comp_apply]
  rw [
    ← integral_map hm.aemeasurable hj.aestronglyMeasurable,ha,ENNReal.toReal_add hk hg,
    toReal_klDiv_of_measure_eq hac (by simp)]
end P23081
