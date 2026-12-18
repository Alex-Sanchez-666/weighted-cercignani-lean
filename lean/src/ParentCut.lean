import ParentRoute
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {x : GasTuple s} {L : Set (GasTuple s)} {r u : ℝ} {y w : Fin s → R3}

theorem SegmentedTrack.earlier (h : SegmentedTrack d t x X L) (hd : 0 < d)
    (hr : r ∈ Ioc 0 t) (hu : 0 ≤ u)
    (hg : Route d u y w r (phasePos (X r)) (phaseVel (X r)))
    (ha : u = 0 ∨ y ∈ allowed d s) :
    y = phasePos (X u) ∧ w = phaseVel (X u) := by
  have hf := h.prefixPath r hr
  unfold phaseRoute at hf
  rcases hu.eq_or_lt with he|he
  · subst u
    simpa using (hg.reverse 0).endpointEq (hf.reverse 0) hd
  have hh := ((hg.peel hd he hf).interior hd (ha.resolve_left he.ne')).reverse r
  rw [sub_self,sub_sub_cancel,neg_neg,neg_neg] at hh
  exact hh.endpointEq (h.prefixPath u ⟨he,hg.strictTime.le.trans hr.2⟩) hd

theorem SegmentedTrack.later (h : SegmentedTrack d t x X L) (hd : 0 < d)
    (hu : 0 ≤ u) (hr : r ≤ t) (hg : Route d u (phasePos (X u)) (phaseVel (X u)) r y w)
    (ha : u = 0 ∨ phasePos (X u) ∈ allowed d s) :
    y = phasePos (X r) ∧ w = phaseVel (X r) := by
  have hh := h.prefixPath r ⟨hu.trans_lt hg.strictTime,hr⟩
  rcases hu.eq_or_lt with he|he
  · subst u; exact hg.endpointEq hh hd
  exact (Route.glue (h.prefixPath u ⟨he,hg.strictTime.le.trans hr⟩)
    (ha.resolve_left he.ne') hg).endpointEq hh hd

theorem mixedObservedFree {z v a : Fin (k+1+s) → R3} {i j : Fin (k+1+s)} {n : R3}
    (hb : BinaryHit d z v a i j n) (hc : hiddenColor s (k+1) i ≠ hiddenColor s (k+1) j) :
    z ∘ obsIndex (k+1) ∈ allowed d s := by
  obtain ⟨l,m,q,hh⟩ := mixedOrientation hb hc
  intro a b hab
  apply hh.2.2.2.2.2.2.2 _ _ ((observedInj s (k+1)).ne hab) <;> simp [obsIndex,hidIndex]
end P23081
