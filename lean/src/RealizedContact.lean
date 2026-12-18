import FiniteStable
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {x : GasTuple s} {L : Set (GasTuple s)} {r : ℝ} {p : GasTuple (k+1)}
  {i : Fin s} {j : Fin (k+1)} {n : R3}

def markedContact (d : ℝ) (X : ℝ → GasTuple s) (r : ℝ) (p : GasTuple (k+1)) (b : Bool) :=
  ∃ (i : Fin s) (j : Fin (k+1)) (n : R3),
    ‖n‖ = 1 ∧ (X r i).1 - (atImpact r p j).1 = d • n ∧
    hitSign b (inner ℝ ((X r i).2 - (atImpact r p j).2) n) ∧
    singleContact d (joinedLine X r p) (obsIndex (k+1) i) (hidIndex s j)

theorem recoverPartner (h : (X r i).1 - (atImpact r p j).1 = d • n) :
    p = impactMap (toIntercept r (X r) i).1 (toIntercept r (X r) i).2 d j
      ((splitPartner j p).2,(atImpact r p j).2,r,n) := by
  have hh : freePartner (toIntercept r (X r) i).1 (toIntercept r (X r) i).2 d r
      (atImpact r p j).2 n = p j := by
    refine Prod.ext ?_ rfl
    simp only [atImpact,travel,back,zero_sub,neg_smul,sub_neg_eq_add] at h
    simp only [freePartner,toIntercept,travel,back,atImpact,sub_zero,smul_sub]
    rw [← h]
    abel
  change p = insertPartner j (freePartner _ _ _ _ _ _) _
  rw [hh,← splitPartnerInv]
  exact ((splitPartner j).symm_apply_apply p).symm

theorem SegmentedTrack.realize (h : SegmentedTrack d t x X L) (hd : 0 < d)
    (hr : r ∈ Ioo 0 t) (hc : markedContact d X r p b) :
    ∃ l : FlightLabel L k, p ∈ (cleanLinePatch hd h.balance.1 t b l).region d ∧
      (cleanLinePatch hd h.balance.1 t b l).clock hd p = r := by
  obtain ⟨i,j,n,hn,he,hv,hs⟩ := hc
  let l : FlightLabel L k := (⟨toIntercept r (X r),h.lines r ⟨hr.1.le,hr.2.le⟩⟩,i,j)
  exact ⟨l,cleanLineMember hd h.balance.1 t b l ⟨hr,rfl⟩ hn hv (recoverPartner he) hs⟩
end P23081
