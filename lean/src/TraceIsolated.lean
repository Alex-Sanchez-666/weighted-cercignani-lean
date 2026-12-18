import ExtraContact
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

theorem partnerClosed (hd : 0 < d) (f : GasField) (r : ℝ) {y : GasTuple k}
    (hh : partnerTrace f d r x i w n j y ≠ 0) :
    mixedState d x i w n j y ∈ closedTuple d (k+1+s) := by
  change ClosedGas d (phasePos (mixedState d x i w n j y))
  rw [← mixedPosition]
  exact incomingClosed hd f r (x := mixedBefore d x i w n j y) hh

theorem partnerIsolated (hd : 0 < d) (hx : x ∈ permitted d s)
    (hn : cleanNormal d x i w n) (j : Fin (k+1)) (f : GasField) (r : ℝ) :
    ∀ᵐ y : GasTuple k, partnerTrace f d r x i w n j y ≠ 0 →
      singleContact d (mixedState d x i w n j y) (obsIndex (k+1) i) (hidIndex s j) := by
  let p : GasState := ((x i).1-d • n,w)
  filter_upwards [extraFree hd p j,ae_all_iff.mpr (fun l : Fin s =>
    ae_all_iff.mpr (extraSphere (k := k) (x l).1 d))] with y hy hz
  intro hh a b hab hu hv
  have hc := partnerClosed hd f r hh a b hab
  refine lt_of_le_of_ne hc (Ne.symm ?_)
  obtain ⟨l,rfl⟩ := (tupleOrder s (k+1)).surjective a
  obtain ⟨m,rfl⟩ := (tupleOrder s (k+1)).surjective b
  simp only [mixedState]
  cases l with
  | inl l =>
    cases m with
    | inl m =>
      rw [tupleJoinLeft,tupleJoinLeft]
      exact (hx l m (fun he => hab (by rw [he]))).ne'
    | inr m =>
      rw [tupleJoinLeft,tupleJoinRight,norm_sub_rev]
      cases m using Fin.succAboveCases j with
      | x =>
        rw [insertPartner,Fin.insertNth_apply_same]
        exact hn.2.2 l (fun he => hu ⟨by rw [he]; rfl,rfl⟩)
      | p a =>
        rw [insertPartner,Fin.insertNth_apply_succAbove]
        exact hz l a
  | inr l =>
    cases m with
    | inl m =>
      rw [tupleJoinRight,tupleJoinLeft]
      cases l using Fin.succAboveCases j with
      | x =>
        rw [insertPartner,Fin.insertNth_apply_same]
        exact hn.2.2 m (fun he => hv ⟨rfl,by rw [he]; rfl⟩)
      | p a =>
        rw [insertPartner,Fin.insertNth_apply_succAbove]
        exact hz m a
    | inr m =>
      rw [tupleJoinRight,tupleJoinRight]
      exact hy l m (fun he => hab (by rw [he]))
end P23081
