import ParentCut
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {x : GasTuple s} {L : Set (GasTuple s)} {r u : ℝ} {p q : GasTuple (k+1)}

def opensAt (d : ℝ) (X : ℝ → GasTuple s) (r : ℝ) (p : GasTuple (k+1)) :=
  r = 0 ∨ 0 < r ∧ markedContact d X r p true

def closesAt (d t : ℝ) (X : ℝ → GasTuple s) (r : ℝ) (p : GasTuple (k+1)) :=
  r = t ∨ r < t ∧ markedContact d X r p false

theorem SegmentedTrack.backwardMark (h : SegmentedTrack d t x X L) (hd : 0 < d)
    (hr : r ∈ Ioc 0 t)
    {y v : Fin (k+1+s) → R3}
    (hg : Route d 0 y v r (phasePos (joinedLine X r q)) (phaseVel (joinedLine X r q))) :
    ∃ u p, opensAt d X u p ∧ betweenContacts d X u p r q := by
  rcases hg.lastMixed (hiddenColor s (k+1)) with hh|⟨a,z,w,g,i,j,n,h1,hb,hc,h2⟩
  · have hp := hh.restrictRoute (observedInj _ _) (observedIff _ _)
    rw [joinedObsPos,joinedObsVel] at hp
    obtain ⟨ha,hb⟩ := h.earlier hd hr le_rfl hp (.inl rfl)
    obtain ⟨p,he,hf⟩ := realizeJoined ha hb
    refine ⟨0,p,.inl rfl,?_⟩
    unfold betweenContacts
    rwa [he,hf]
  have hp := h2.restrictRoute (observedInj _ _) (observedIff _ _)
  rw [joinedObsPos,joinedObsVel] at hp
  obtain ⟨ha,hu⟩ := h.earlier hd hr h1.strictTime.le hp (.inr (mixedObservedFree hb hc))
  obtain ⟨p,he,hf⟩ := realizeJoined ha hu
  refine ⟨a,p,.inr ⟨h1.strictTime,markedDeparture (i := i) (j := j) (n := n) (v := w) ?_ hc⟩,?_⟩
  · rwa [he,hf]
  unfold betweenContacts
  rwa [he,hf]

theorem SegmentedTrack.forwardMark (h : SegmentedTrack d t x X L) (hd : 0 < d)
    (hu : 0 ≤ u) (ha : u = 0 ∨ phasePos (X u) ∈ allowed d s)
    {y v : Fin (k+1+s) → R3}
    (hg : Route d u (phasePos (joinedLine X u p)) (phaseVel (joinedLine X u p)) t y v) :
    ∃ r q, closesAt d t X r q ∧ betweenContacts d X u p r q := by
  rcases hg.firstMixed (hiddenColor s (k+1)) with hh|⟨a,z,w,g,i,j,n,h1,hb,hc,h2⟩
  · have hp := hh.restrictRoute (observedInj _ _) (observedIff _ _)
    rw [joinedObsPos,joinedObsVel] at hp
    obtain ⟨hc,hb⟩ := h.later hd hu le_rfl hp ha
    obtain ⟨q,he,hf⟩ := realizeJoined hc hb
    refine ⟨t,q,.inl rfl,?_⟩
    unfold betweenContacts
    rwa [he,hf]
  have hp := h1.restrictRoute (observedInj _ _) (observedIff _ _)
  rw [joinedObsPos,joinedObsVel] at hp
  obtain ⟨hl,hm⟩ := h.later hd hu h2.strictTime.le hp ha
  obtain ⟨q,he,hf⟩ := realizeJoined hl hm
  refine ⟨a,q,.inr ⟨h2.strictTime,markedArrival (i := i) (j := j) (n := n) (w := g) ?_ hc⟩,?_⟩
  · rwa [he,hf]
  unfold betweenContacts
  rwa [he,hf]
end P23081
