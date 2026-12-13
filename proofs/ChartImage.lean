import MixedCancel
open MeasureTheory Set
namespace P23081
variable {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [SecondCountableTopology X]
    [BorelSpace X] {μ : Measure X} {ι : Type} [Countable ι] [Nonempty ι]

theorem chartImageLe (C : ι → VolumeChart μ) {F : X → X} (hf : Measurable F)
    {A : Set X} (ha : MeasurableSet A)
    (hc : ∀ x ∈ A, ∃ i, x ∈ (C i).dom ∧ (C i).act x = F x) :
    μ (F '' A) ≤ μ A := by
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let S := fun n => (A ∩ (C (e n)).dom) ∩ {x | (C (e n)).act x = F x}
  have hm (n) : MeasurableSet (S n) :=
    (ha.inter (C (e n)).setMeas).inter (measurableSet_eq_fun (C (e n)).meas hf)
  have hu : F '' A ⊆ ⋃ n, (C (e n)).act '' disjointed S n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hh⟩ := hc x hx
    obtain ⟨k,rfl⟩ := he i
    have hs : x ∈ ⋃ n, disjointed S n := by
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨k,⟨hx,hi⟩,hh⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨n,x,hn,(disjointed_subset S n hn).2⟩
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum (fun n => (C (e n)).bound (disjointed S n)
    (fun _ h => (disjointed_subset S n h).1.2))).trans ?_
  rw [← measure_iUnion (disjoint_disjointed S) (MeasurableSet.disjointed hm),iUnion_disjointed]
  exact measure_mono (iUnion_subset fun _ _ h => h.1.1)
end P23081
