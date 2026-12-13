import PartnerTrace
open MeasureTheory Real Set
namespace P23081
variable {k : ℕ}

def splitPartner (j : Fin (k+1)) : GasTuple (k+1) ≃ᵐ GasState × GasTuple k :=
  MeasurableEquiv.piFinSuccAbove (fun _ => GasState) j

theorem splitPartnerVolume (j : Fin (k+1)) :
    MeasurePreserving (splitPartner j) volume (volume.prod volume) :=
  measurePreserving_piFinSuccAbove (fun _ => (volume : Measure GasState)) j

theorem splitPartnerInv (j : Fin (k+1)) (p : GasState) (y : GasTuple k) :
    (splitPartner j).symm (p,y) = insertPartner j p y := rfl

theorem partnerIntegral (j : Fin (k+1)) {g : GasTuple (k+1) → ENNReal} (hg : Measurable g) :
    (∫⁻ z, g z) = ∫⁻ y : GasTuple k, ∫⁻ p : GasState, g (insertPartner j p y) := by
  rw [← (splitPartnerVolume j).symm.lintegral_comp hg]
  exact lintegral_prod_symm _ (hg.comp (splitPartner j).symm.measurable).aemeasurable

def partnerEvent (a v : R3) (d : ℝ) (j : Fin (k+1))
    (D : Set (GasTuple k × R3 × ℝ × R3)) : Set (GasTuple (k+1)) :=
  {z | tubeEvent a v d {q | ((splitPartner j z).2,q) ∈ D} (splitPartner j z).1}

theorem partnerEventInsert (a v : R3) (d : ℝ) (j : Fin (k+1))
    (D : Set (GasTuple k × R3 × ℝ × R3)) (y : GasTuple k) :
    (fun p => insertPartner j p y) ⁻¹' partnerEvent a v d j D =
      tubeState a v d '' stateCut {q | (y,q) ∈ D} := by
  rw [← tubeEventSet]
  ext p
  simp only [partnerEvent,mem_preimage,mem_setOf_eq,← splitPartnerInv,MeasurableEquiv.apply_symm_apply]
end P23081
