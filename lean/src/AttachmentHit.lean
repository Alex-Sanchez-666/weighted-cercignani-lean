import AttachmentNormal
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ} {x : GasTuple s} {i : Fin s} {w n : R3}

theorem cleanNormal.isolated (hn : cleanNormal d x i w n)
    (hc : attachParticle d x i w n ∈ closedTuple d (s+1)) {j : Fin s} (hj : i ≠ j) :
    d < ‖(x i).1-d • n-(x j).1‖ := by
  have hh := hc (0 : Fin (s+1)) j.succ (Fin.succ_ne_zero j).symm
  simp only [packSector,attachParticle,Fin.cons_zero,Fin.cons_succ] at hh
  exact lt_of_le_of_ne hh (hn.2.2 j hj).symm

theorem cleanNormal.hit (hn : cleanNormal d x i w n) (hx : x ∈ permitted d s)
    (hc : attachParticle d x i w n ∈ closedTuple d (s+1)) :
    let z := attachParticle d x i w n
    let v := fun k => (z k).2
    BinaryHit d (fun k => (z k).1) v (bounce v i.succ 0 n) i.succ 0 n := by
  obtain ⟨ha,hb⟩ := attachIncoming d x i w n hn
  refine ⟨Fin.succ_ne_zero i,hn.1,ha,hb,by simp [bounce],by simp [bounce,(Fin.succ_ne_zero i).symm],?_,?_⟩
  · intro k hk hl; simp [bounce,hk,hl]
  intro a b hab hu hv
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact False.elim (hab rfl)
    | succ b =>
      have hne : i ≠ b := fun he => hv ⟨rfl,congrArg Fin.succ he.symm⟩
      simpa only [attachParticle,Fin.cons_zero,Fin.cons_succ] using hn.isolated hc hne
  | succ a =>
    cases b using Fin.cases with
    | zero =>
      have hne : i ≠ a := fun he => hu ⟨congrArg Fin.succ he.symm,rfl⟩
      rw [norm_sub_rev]
      simpa only [attachParticle,Fin.cons_zero,Fin.cons_succ] using hn.isolated hc hne
    | succ b =>
      simp only [attachParticle,Fin.cons_succ]
      exact hx a b (fun he => hab (congrArg Fin.succ he))

theorem cleanNormal.outgoing (hn : cleanNormal d x i w n) (hd : 0 < d)
    (hx : x ∈ permitted d s) (hc : attachParticle d x i w n ∈ closedTuple d (s+1)) :
    let z := packSector (s+1) (attachParticle d x i w n)
    Outgoing d z.2.1 (-z.2.2) :=
  ((hn.hit hx hc).reverse).outgoing hd
end P23081
