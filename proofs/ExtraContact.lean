import DeepTrack
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

theorem extraSphere (a : R3) (d : ℝ) (i : Fin k) :
    ∀ᵐ y : GasTuple k, ‖(y i).1-a‖ ≠ d := by
  have hh : ∀ᵐ x : R3, ‖x-a‖ ≠ d := by
    rw [ae_iff]
    simpa only [not_not,Metric.sphere,dist_eq_norm] using Measure.addHaar_sphere volume a d
  have hp : ∀ᵐ x : GasState, ‖x.1-a‖ ≠ d := Measure.quasiMeasurePreserving_fst.ae hh
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hu : ∀ᵐ z ∂(volume : Measure GasState).prod (volume : Measure (GasTuple k)),
        ‖z.1.1-a‖ ≠ d := Measure.quasiMeasurePreserving_fst.ae hp
    exact (splitPartnerVolume i).quasiMeasurePreserving.ae hu

theorem extraFree (hd : 0 < d) (p : GasState) (j : Fin (k+1)) :
    ∀ᵐ y : GasTuple k, ∀ a b, a ≠ b →
      ‖(insertPartner j p y a).1-(insertPartner j p y b).1‖ ≠ d := by
  filter_upwards [(sectorAEiff hd).mp (offContactAE hd) k,
    ae_all_iff.mpr (extraSphere (k := k) p.1 d)] with y hy hz
  intro a b hab
  cases a using Fin.succAboveCases j <;> cases b using Fin.succAboveCases j
  · exact False.elim (hab rfl)
  · rw [norm_sub_rev]
    simp only [insertPartner,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact hz _
  · simp only [insertPartner,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact hz _
  · rename_i l m
    simp only [insertPartner,Fin.insertNth_apply_succAbove]
    exact hy l m (fun he => hab (congrArg j.succAbove he))

theorem incomingClosed (hd : 0 < d) (f : GasField) (t : ℝ)
    (hn : incomingWeight f d t (packSector s x) ≠ 0) : x ∈ closedTuple d s := by
  by_contra hh
  let z := packSector s x
  have ho : z ∉ noOverlap d := fun ha => hh (fun i j hij => (ha i j hij).le)
  have he : ¬ ∃ l, backwardValid d (z.2,t) l := by
    rintro ⟨l,hl⟩
    exact hh (((ValidCode.path hl).reverse t).closedEnd hd)
  apply hn
  change incomingWeight f d t z = _
  simp [incomingWeight,he,startWeight,ho]
end P23081
