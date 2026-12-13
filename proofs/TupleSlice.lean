import PhysicalVolume
open MeasureTheory Set Filter
namespace P23081
noncomputable section
variable {s n : ℕ} {w : Cloud → ENNReal}
instance tupleSigma (n : ℕ) : SigmaFinite (volume : Measure (GasTuple n)) :=
  Measure.pi.sigmaFinite (fun _ : Fin n => (volume : Measure GasState))

def tupleOrder (s n : ℕ) : Fin s ⊕ Fin n ≃ Fin (n+s) :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

def tupleSplit (e : Fin s ⊕ Fin n ≃ Fin (n+s)) :
    GasTuple (n+s) ≃ᵐ GasTuple s × GasTuple n :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+s) => GasState) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => GasState))

theorem tupleSplitVolume (e : Fin s ⊕ Fin n ≃ Fin (n+s)) :
    MeasurePreserving (tupleSplit e) volume (volume.prod volume) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (n+s) => (volume : Measure GasState)) e).symm
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin s ⊕ Fin n => volume)).comp h

def tupleJoin (z : GasTuple s × GasTuple n) := (tupleSplit (tupleOrder s n)).symm z

def joinWeight (w : Cloud → ENNReal) (z : GasTuple s × GasTuple n) :=
  w (packSector (n+s) (tupleJoin z))

def sliceMass (w : Cloud → ENNReal) (n : ℕ) (x : GasTuple s) :=
  ∫⁻ y : GasTuple n, joinWeight w (x,y)

def ExchangeableWeight (w : Cloud → ENNReal) : Prop :=
  ∀ N (z : GasTuple N) (p : Equiv.Perm (Fin N)), w (packSector N (z ∘ p)) = w (packSector N z)

theorem joinMeas (hw : Measurable w) : Measurable (joinWeight w (s := s) (n := n)) :=
  hw.comp ((packSectorMeas _).comp (tupleSplit (tupleOrder s n)).symm.measurable)

theorem sliceMeas (hw : Measurable w) (n : ℕ) :
    Measurable (sliceMass w n (s := s)) := (joinMeas hw).lintegral_prod_right'

theorem joinSplitWeight (hs : ExchangeableWeight w)
    (e : Fin s ⊕ Fin n ≃ Fin (n+s)) (z : GasTuple (n+s)) :
    joinWeight w (tupleSplit e z) = w (packSector (n+s) z) := by
  let p := (tupleOrder s n).symm.trans e
  have he : tupleJoin (tupleSplit e z) = z ∘ p := by
    apply (tupleSplit (tupleOrder s n)).injective
    rw [tupleJoin,MeasurableEquiv.apply_symm_apply]
    change splitPick e z = splitPick (tupleOrder s n) (z ∘ p)
    simp [splitPick,p,Function.comp_def]
  rw [joinWeight,he]
  exact hs _ _ _
end
end P23081
