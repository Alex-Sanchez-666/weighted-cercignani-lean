import WindowNormalization
open MeasureTheory Real Set Filter
namespace P23081
variable {s n : ℕ}

theorem completePick (i : Fin s ↪ Fin (n+s)) :
    ∃ e : Fin s ⊕ Fin n ≃ Fin (n+s), ∀ j, e (.inl j) = i j := by
  classical
  let a := Equiv.ofInjective i i.injective
  have hc : Fintype.card ↥(range i)ᶜ = n := by
    rw [Fintype.card_compl_set,← Fintype.card_congr a,Fintype.card_fin,Fintype.card_fin]
    omega
  exact ⟨(Equiv.sumCongr a (Fintype.equivFinOfCardEq hc).symm).trans
    (Equiv.Set.sumCompl (range i)), fun _ => rfl⟩

def splitPick (e : Fin s ⊕ Fin n ≃ Fin (n+s)) (z : GasTuple (n+s)) :
    GasTuple s × GasTuple n := (fun j => z (e (.inl j)),fun j => z (e (.inr j)))

theorem splitPickLaw (P : Measure GasState) [IsProbabilityMeasure P]
    (e : Fin s ⊕ Fin n ≃ Fin (n+s)) :
    MeasurePreserving (splitPick e) (sample P (n+s)) ((sample P s).prod (sample P n)) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (n+s) => P) e).symm
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin s ⊕ Fin n => P)).comp h
end P23081

open MeasureTheory Real Set Filter
namespace P23081
variable {s n : ℕ} {E : Set (GasTuple s)}

def separatedTuples (d : ℝ) (n : ℕ) := packSector n ⁻¹' noOverlap d

theorem separatedMeas (d : ℝ) (n : ℕ) : MeasurableSet (separatedTuples d n) :=
  packSectorMeas n (noOverlapMeas d)

theorem separatedSub {d : ℝ} {z : GasTuple n} (hz : z ∈ separatedTuples d n)
    (i : Fin s ↪ Fin n) : z ∘ i ∈ separatedTuples d s := by
  intro j k hj
  exact hz (i j) (i k) (i.injective.ne hj)

theorem pickBound (P : Measure GasState) [IsProbabilityMeasure P] (d : ℝ)
    (i : Fin s ↪ Fin (n+s)) (hE : MeasurableSet E) :
    sample P (n+s) ({z | z ∘ i ∈ E} ∩ separatedTuples d (n+s)) ≤
      sample P s (E ∩ separatedTuples d s) * sample P n (separatedTuples d n) := by
  obtain ⟨e,he⟩ := completePick i
  rw [← Measure.prod_prod,← (splitPickLaw P e).measure_preimage
    (((hE.inter (separatedMeas d s)).prod (separatedMeas d n)).nullMeasurableSet)]
  apply measure_mono
  rintro z ⟨h,hz⟩
  have hl : (splitPick e z).1 = z ∘ i := by funext j; simp [splitPick,he]
  refine ⟨hl.symm ▸ (show z ∘ i ∈ E ∩ separatedTuples d s from ⟨h,separatedSub hz i⟩),?_⟩
  exact separatedSub hz ⟨fun j => e (.inr j),e.injective.comp Sum.inr_injective⟩
end P23081
