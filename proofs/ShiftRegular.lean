import ShiftRay
open MeasureTheory Real Set Filter
namespace P23081
variable {s k : ℕ} {d : ℝ} {z : GasTuple s}

theorem shiftBad (r : ℝ) (m : ℕ) (h : z ∈ badRay d s m) :
    atImpact r z ∈ badRay d s m := by
  induction m generalizing z with
  | zero =>
    intro hc
    apply h
    intro t
    have hh := hc (t-r)
    have he : (packSector s (atImpact r z)).2.1 = drift (phasePos z) (phaseVel z) r :=
      funext (shiftPosition r z)
    change ¬ SingularContact d (drift (packSector s (atImpact r z)).2.1 (phaseVel z) (t-r)) (phaseVel z) at hh
    rw [he,driftSum,add_sub_cancel] at hh
    exact hh
  | succ m ih =>
    rw [badRay] at h ⊢
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    obtain ⟨y,⟨hy,ht⟩,rfl⟩ := hj
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,atImpact r y,
      ⟨ih hy,ht.1,by rw [shiftGrazing]; exact ht.2⟩,shiftUndo r ht⟩⟩

theorem shiftRegular (r : ℝ) (h : RegularRay d z) : RegularRay d (atImpact r z) := by
  intro m hm
  have hh := shiftBad (-r) m hm
  have he : atImpact (-r) (atImpact r z) = z := by
    funext i; simp [atImpact,travel,back]
  rw [he] at hh
  exact h m hh

def extendibleLine (d : ℝ) (x : GasTuple s) :=
  ∀ k, ∀ᵐ p : GasTuple k, RegularRay d (tupleJoin (x,p))

theorem extendibleAE (hd : 0 < d) (s : ℕ) : ∀ᵐ x : GasTuple s, extendibleLine d x := by
  apply ae_all_iff.mpr
  intro k
  exact Measure.ae_ae_of_ae_prod
    ((tupleSplitVolume (tupleOrder s k)).symm.quasiMeasurePreserving.ae
      (regularRayAE hd (k+s)))

theorem shiftExtendible (r : ℝ) (h : extendibleLine d z) : extendibleLine d (atImpact r z) := by
  intro k
  filter_upwards [(toInterceptVolume r k).quasiMeasurePreserving.ae (h k)] with p hp
  have he : tupleJoin (atImpact r z,p) = atImpact r (tupleJoin (z,toIntercept r p)) := by
    funext i
    obtain ⟨j,rfl⟩ := (tupleOrder s k).surjective i
    cases j with
    | inl a => simp [atImpact,tupleJoinLeft]
    | inr a =>
      simp only [atImpact,tupleJoinRight]
      exact (congrFun (impactCancel r p) a).symm
  rw [he]
  exact shiftRegular r hp
end P23081
