import ImpactVolume
open MeasureTheory Set Filter
namespace P23081
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
structure VolumeChart (μ : Measure X) where
  dom : Set X
  act : X → X
  setMeas : MeasurableSet dom
  meas : Measurable act
  bound : ∀ S, S ⊆ dom → μ (act '' S) ≤ μ S

def unitChart (μ : Measure X) : VolumeChart μ :=
  ⟨univ,id,MeasurableSet.univ,measurable_id,fun _ _ => by simp⟩

def VolumeChart.after (a b : VolumeChart μ) : VolumeChart μ where
  dom := b.dom ∩ b.act ⁻¹' a.dom
  act := a.act ∘ b.act
  setMeas := b.setMeas.inter (b.meas a.setMeas)
  meas := a.meas.comp b.meas
  bound S h := by
    rw [image_comp]
    exact (a.bound _ (image_subset_iff.mpr (h.trans inter_subset_right))).trans
      (b.bound _ (h.trans inter_subset_left))

theorem chartVolumeBound [NormedAddCommGroup X] [SecondCountableTopology X] [BorelSpace X] {ι : Type} [Countable ι] [Nonempty ι]
    (C : ι → VolumeChart μ) {F G : X → X} (hf : Measurable F) (hg : Measurable G)
    (hinv : ∀ᵐ x ∂μ, G (F x) = x)
    (hc : ∀ x, ∃ i, F x ∈ (C i).dom ∧ (C i).act (F x) = x) :
    μ.map F ≤ μ := by
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  apply Measure.le_iff.mpr
  intro E hE
  let S := fun n => (E ∩ (C (e n)).dom) ∩ {y | (C (e n)).act y = G y}
  have hm (n) : MeasurableSet (S n) :=
    (hE.inter (C (e n)).setMeas).inter (measurableSet_eq_fun (C (e n)).meas hg)
  rw [Measure.map_apply hf hE]
  have hu : F ⁻¹' E ≤ᵐ[μ] ⋃ n, (C (e n)).act '' disjointed S n := by
    filter_upwards [hinv] with x hx
    intro hxE
    obtain ⟨i,hi,ha⟩ := hc x
    obtain ⟨k,rfl⟩ := he i
    have hs : F x ∈ ⋃ n, disjointed S n := by
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨k,⟨hxE,hi⟩,ha.trans hx.symm⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨n,F x,hn,((disjointed_subset S n hn).2 : _ = G (F x)).trans hx⟩
  refine (measure_mono_ae hu).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum (fun n => (C (e n)).bound (disjointed S n)
    (fun _ h => (disjointed_subset S n h).1.2))).trans ?_
  rw [← measure_iUnion (disjoint_disjointed S) (MeasurableSet.disjointed hm),iUnion_disjointed]
  exact measure_mono (iUnion_subset fun _ _ h => h.1.1)
end P23081
