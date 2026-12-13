import WeightedKL
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {P Q R : Measure Cloud} {U B G : Measure GasState} {n : ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    [IsProbabilityMeasure U] [IsProbabilityMeasure B] [IsProbabilityMeasure G]
    {w : GasState → ℝ}

theorem Pooling.support (h : Pooling P U n) (hm : Measurable w) (hn : ∀ x, 0 ≤ w x) :
    (∀ᵐ z ∂P, 0 < cloudProduct w z) ↔ ∀ᵐ x ∂U, 0 < w x := by
  rw [← h.all (measurableSet_lt measurable_const hm)]
  apply eventually_congr
  filter_upwards with z
  constructor
  · intro hp i
    by_contra! hi
    have hz := le_antisymm hi (hn _)
    exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  · intro ht
    exact Finset.prod_pos fun i _ => ht i

theorem Pooling.logProduct (h : Pooling P U n) (hm : Measurable w) (hp : ∀ᵐ x ∂U, 0 < w x) :
    (fun z => log (cloudProduct w z)) =ᵐ[P] particleSum (fun x => log (w x)) := by
  filter_upwards [(h.all (measurableSet_lt measurable_const hm)).mpr hp] with z hz
  exact log_prod _ _ (fun i _ => (hz i).ne')

theorem Pooling.finiteKL (h : Pooling P U n) (hf : klDiv P Q ≠ ⊤) (hg : klDiv U B ≠ ⊤)
    (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hr : R = densityLaw Q (cloudProduct w)) (hb : G = densityLaw B w)
    (hi : Integrable (fun x => max (log (w x)) 0) U) :
    klDiv P R ≠ ⊤ ↔ klDiv U G ≠ ⊤ := by
  have ha : P ≪ R ↔ U ≪ G := by
    rw [weightedAC hf (cloudProductMeas hm) hr,weightedAC hg hm hb,h.support hm hn]
  by_cases hc : U ≪ G
  · rw [weightedFinite hf (cloudProductMeas hm) (cloudProductNonneg hn) hr (ha.mpr hc),
      weightedFinite hg hm hn hb hc]
    exact (integrable_congr (h.logProduct hm ((weightedAC hg hm hb).mp hc))).trans (h.signed hm.log hi)
  · rw [klDiv_of_not_ac (mt ha.mp hc),klDiv_of_not_ac hc]

theorem Pooling.differenceKL (h : Pooling P U n) (hf : klDiv P Q ≠ ⊤) (hg : klDiv U B ≠ ⊤)
    (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hr : R = densityLaw Q (cloudProduct w)) (hb : G = densityLaw B w)
    (ht : klDiv U G ≠ ⊤) :
    klDiv P R ≠ ⊤ ∧ (klDiv P Q).toReal - (klDiv P R).toReal =
      n*((klDiv U B).toReal - (klDiv U G).toReal) := by
  have ha := (klDiv_ne_top_iff.mp ht).1
  have hi := (weightedFinite hg hm hn hb ha).mp ht
  have hj := (h.finiteKL hf hg hm hn hr hb (hi.sup (integrable_const 0))).mpr ht
  refine ⟨hj,?_⟩
  rw [weightedKL hf (cloudProductMeas hm) (cloudProductNonneg hn) hr hj,
    integral_congr_ae (h.logProduct hm ((weightedAC hg hm hb).mp ha)),
    (h.test _ hm.log hi).2,weightedKL hg hm hn hb ht]
  ring
end P23081
