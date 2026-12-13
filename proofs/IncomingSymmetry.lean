import TubeEvent
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d t : ℝ}

theorem backwardPermute (hd : 0 < d) {z : Sector N} {l : FlightCode N}
    (hl : backwardValid d (z,t) l) (p : Equiv.Perm (Fin N)) :
    ∃ m, backwardValid d (permuteSector p z,t) m ∧
      forgetLabels (backwardResult d (permuteSector p z,t) m) =
        forgetLabels (backwardResult d (z,t) l) := by
  change ValidCode d t 0 z.1 (-z.2) l at hl
  obtain ⟨m,hm,he⟩ := (hl.route.permute p).encode hd
  refine ⟨m,hm,?_⟩
  change forgetLabels (turnCloud ⟨N,runCode d t 0 (z.1 ∘ p) ((-z.2) ∘ p) m⟩) = _
  rw [he]
  exact forgetPermute p (backwardResult d (z,t) l).2

theorem incomingSymmetric (hd : 0 < d) (f : GasField) (t : ℝ) :
    ExchangeableWeight (incomingWeight f d t) := by
  intro N z p
  by_cases ht : t = 0
  · simp only [incomingWeight,ht,if_true]
    exact startSnapshot hd f (forgetPermute p (packSector N z).2)
  by_cases h : ∃ l, backwardValid d ((packSector N z).2,t) l
  · obtain ⟨l,hl⟩ := h
    obtain ⟨m,hm,he⟩ := backwardPermute hd hl p
    rw [incomingCode hd f (z := packSector N (z ∘ p)) hm,incomingCode hd f (z := packSector N z) hl]
    exact startSnapshot hd f he
  have hh : ¬ ∃ m, backwardValid d ((packSector N (z ∘ p)).2,t) m := by
    rintro ⟨m,hm⟩
    obtain ⟨l,hl,_⟩ := backwardPermute hd hm p.symm
    have he : permuteSector p.symm (packSector N (z ∘ p)).2 = (packSector N z).2 := by
      apply Prod.ext <;> funext i <;> simp [permuteSector,packSector]
    rw [he] at hl
    exact h ⟨l,hl⟩
  simp only [incomingWeight,if_neg ht,dif_neg h,dif_neg hh]
end P23081
