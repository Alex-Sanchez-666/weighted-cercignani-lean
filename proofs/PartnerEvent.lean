import PartnerVolume
open MeasureTheory Real Set
namespace P23081
variable {k : ℕ} {b : Bool} {d : ℝ} {D : Set (GasTuple k × R3 × ℝ × R3)}

theorem phaseMeasImage {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PolishSpace X] {E : Set X} {F : X → X} (hm : MeasurableSet E) (hf : Measurable F)
    (hi : InjOn F E) : MeasurableSet (F '' E) := hm.image_of_measurable_injOn hf hi

theorem partnerEventMeas (a v : R3) (hd : 0 < d) (j : Fin (k+1)) (hm : MeasurableSet D)
    (hs : ∀ y, tubeOneSide {q | (y,q) ∈ D} v b) :
    MeasurableSet (partnerEvent a v d j D) := by
  let E : Set (GasState × GasTuple k) := {z | z.1 ∈ stateCut {q | (z.2,q) ∈ D}}
  let F := fun z : GasState × GasTuple k => (tubeState a v d z.1,z.2)
  have hE : MeasurableSet E := by
    have hf : Measurable (fun z : GasState × GasTuple k =>
        (z.2,z.1.2,‖z.1.1‖,tubeNormal z.1.1)) := by unfold tubeNormal; fun_prop
    exact ((measurableSet_singleton (0:R3)).compl.preimage measurable_fst.fst).inter (hm.preimage hf)
  have hF : Measurable F := by unfold F tubeState tubePoint tubeNormal; fun_prop
  have hi : InjOn F E := by
    rintro ⟨p,y⟩ hp ⟨q,z⟩ hq he
    obtain rfl : y = z := congrArg Prod.snd he
    exact Prod.ext (tubeStateInj a v hd (hs y) hp hq (congrArg Prod.fst he)) rfl
  have he : partnerEvent a v d j D = (splitPartner j) ⁻¹' (F '' E) := by
    ext z
    change (splitPartner j z).1 ∈ {p | tubeEvent a v d {q | ((splitPartner j z).2,q) ∈ D} p} ↔ _
    rw [tubeEventSet]
    constructor
    · rintro ⟨p,hp,hq⟩
      exact ⟨(p,(splitPartner j z).2),hp,Prod.ext hq rfl⟩
    rintro ⟨⟨p,y⟩,hp,hq⟩
    have hy : y = (splitPartner j z).2 := congrArg Prod.snd hq
    subst y
    exact ⟨p,hp,congrArg Prod.fst hq⟩
  rw [he]
  exact (phaseMeasImage hE hF hi).preimage (splitPartner j).measurable
end P23081
