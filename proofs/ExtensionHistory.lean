import ShiftRegular
open MeasureTheory Real Set Filter
namespace P23081
variable {s k : ℕ} {d t : ℝ} {x : GasTuple s}

def extensionBad (d : ℝ) (s : ℕ) :=
  ⋃ m, preRays d {z : GasTuple s | ¬ extendibleLine d (flipLine z)} m

theorem extensionBadNull (hd : 0 < d) (s : ℕ) : volume (extensionBad d s) = 0 :=
  measure_iUnion_null (preRaysNull
    (ae_iff.mp ((flipLineVolume s).quasiMeasurePreserving.ae (extendibleAE hd s))) d)

theorem extensionTransfer {u R : ℝ} {y v z w : Fin s → R3}
    (h : RegularPath d u y v t z w) (hd : 0 < d)
    (he : intercept (R-t) z (-w) ∉ extensionBad d s) :
    extendibleLine d (intercept u y v) := by
  have hh : extendibleLine d (flipLine (intercept (R-u) y (-v))) := by
    by_contra hn
    exact he (mem_iUnion.mpr ((h.reverse R).pullback hd (S := {a | ¬ extendibleLine d (flipLine a)})
      ⟨0,hn⟩))
  have ha := shiftExtendible (-R) hh
  have hb : atImpact (-R) (flipLine (intercept (R-u) y (-v))) = intercept u y v := by
    funext i
    apply Prod.ext
    · rw [shiftPosition]
      simp only [flipLine,intercept,Pi.neg_apply,neg_neg]; module
    simp [atImpact,travel,flipLine,intercept]
  rwa [hb] at ha

theorem SegmentedTrack.suffix {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    (h : SegmentedTrack d t x X L) (hd : 0 < d) (ht : 0 < t) {u : ℝ} (hu : u ∈ Icc 0 t) :
    RegularPath d u (phasePos (X u)) (phaseVel (X u)) t (phasePos x) (phaseVel x) := by
  have hf := h.prefixPath t ⟨ht,le_rfl⟩
  rw [h.finish] at hf
  rcases hu.1.eq_or_lt with he|hg
  · subst u; exact Route.regular hf
  rcases hu.2.eq_or_lt with he|hl
  · subst u
    rw [h.finish]
    have hh := (Route.regular hf).closedEnd hd
    have hz0 : drift (phasePos x) (phaseVel x) 0 = phasePos x := by funext i; simp [drift]
    have hz : ∀ a ∈ Icc 0 (t-t), ClosedGas d (drift (phasePos x) (phaseVel x) a) := by
      intro a ha
      have he : a = 0 := by linarith [ha.1,ha.2]
      rwa [he,hz0]
    have hr := RegularPath.flight _ _ (le_refl t) hz (by simp)
    simpa [hz0] using hr
  rcases Route.cut (h.prefixPath u ⟨hg,hl.le⟩) hd hl hf with ha|⟨_,_,_,_,hb,ha⟩
  · exact ha.regular
  exact .trans (.hit hb) ha.regular
end P23081
