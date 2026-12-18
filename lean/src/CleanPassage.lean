import RouteMarks
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {x : GasTuple s} {L : Set (GasTuple s)} {r u : ℝ} {p q : GasTuple (k+1)}

def SegmentedTrack.family (h : SegmentedTrack d t x X L) (hd : 0 < d) (k : ℕ) (b : Bool) :=
  cleanFamily hd h.balance.1 t b L k

theorem SegmentedTrack.openLabel (h : SegmentedTrack d t x X L) (hd : 0 < d)
    (hu : u < t) (ha : opensAt d X u p) :
    ∃ i, p ∈ (h.family hd k true).zone i ∧ (h.family hd k true).time i p = u := by
  rcases ha with he|⟨hr,hc⟩
  · exact ⟨none,mem_univ _,he.symm⟩
  obtain ⟨l,hl,he⟩ := h.realize hd ⟨hr,hu⟩ hc
  exact ⟨some l,hl,he⟩

theorem SegmentedTrack.closeLabel (h : SegmentedTrack d t x X L) (hd : 0 < d)
    (hr : 0 < r) (ha : closesAt d t X r q) :
    ∃ j, q ∈ (h.family hd k false).zone j ∧ (h.family hd k false).time j q = r := by
  rcases ha with he|⟨ht,hc⟩
  · exact ⟨none,mem_univ _,he.symm⟩
  obtain ⟨l,hl,he⟩ := h.realize hd ⟨hr,ht⟩ hc
  exact ⟨some l,hl,he⟩

theorem SegmentedTrack.makePassage (h : SegmentedTrack d t x X L) (hd : 0 < d)
    {i j : Option (FlightLabel L k)} (hp : p ∈ (h.family hd k true).zone i)
    (hq : q ∈ (h.family hd k false).zone j)
    (hg : betweenContacts d X ((h.family hd k true).time i p) p ((h.family hd k false).time j q) q) :
    passage (h.family hd k true) (h.family hd k false) i j p q := by
  cases i with
  | none =>
    cases j with
    | none => exact hg
    | some j => exact ⟨hq,hg⟩
  | some i =>
    have hs := cleanLineSingle (t := t) (b := true) hd h.balance.1 i hp
    cases j with
    | none => exact ⟨hp,hs,hg⟩
    | some j => exact ⟨hp,hq,hs,hg⟩

theorem SegmentedTrack.passBackward (h : SegmentedTrack d t x X L) (hd : 0 < d)
    (ht : 0 < t) {j : Option (FlightLabel L k)} (hq : q ∈ (h.family hd k false).zone j)
    (hg : ∃ y v, Route d 0 y v ((h.family hd k false).time j q)
      (phasePos (joinedLine X ((h.family hd k false).time j q) q))
      (phaseVel (joinedLine X ((h.family hd k false).time j q) q))) :
    ∃ i p, passage (h.family hd k true) (h.family hd k false) i j p q := by
  have hr : (h.family hd k false).time j q ∈ Ioc 0 t := by
    cases j with
    | none => exact ⟨ht,le_rfl⟩
    | some j =>
      have hh := (h.family hd k false).inside j q hq
      exact ⟨hh.1,hh.2.le⟩
  obtain ⟨y,v,hg⟩ := hg
  obtain ⟨a,z,ha,hb⟩ := h.backwardMark hd hr hg
  obtain ⟨i,hi,he⟩ := h.openLabel hd ((InternalRoute.route hb).strictTime.trans_le hr.2) ha
  exact ⟨i,z,h.makePassage hd hi hq (by rwa [he])⟩
end P23081
