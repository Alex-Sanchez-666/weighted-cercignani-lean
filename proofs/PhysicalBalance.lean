import SafeTrack
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}


theorem CloudWindow.cleanBalanceAE (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : 0 < t) (s : ℕ) :
    ∀ᵐ x : GasTuple s, x ∈ closedTuple d s →
      ∃ X L, ∃ hs : SegmentedTrack d t x X L, ∀ k : ℕ,
        sliceMass (incomingWeight f d t) (k+1) x + cleanFlux hs hd k f false =
        sliceMass (incomingWeight f d 0) (k+1) (X 0) + cleanFlux hs hd k f true := by
  have he : ∀ᵐ z, z ∉ extensionBad d s := by rw [ae_iff]; simpa using extensionBadNull hd s
  filter_upwards [stableDomainAE hd ht.le s,(flipLineVolume s).quasiMeasurePreserving.ae he] with x hx ha
  intro hc
  obtain ⟨X,L,hs⟩ := segmentedTrackExists hd ht hx hc
  have hu : sweepRay 0 x = flipLine x := by funext i; simp [sweepRay,flipLine,intercept]
  obtain ⟨M,hm,hg⟩ := hs.safeLines hd ht (a := 0) (by rwa [hu])
  exact ⟨X,M,hm,fun k => hm.cleanBalance hd ht hw (hg _)⟩
end P23081
