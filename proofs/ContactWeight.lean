import TreeGaussian
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}

def arrives (d t : ℝ) (z : Cloud) (a : Sector z.1) : Prop :=
  a.1 ∈ allowed d z.1 ∧ RegularPath d 0 a.1 a.2 t z.2.1 z.2.2

noncomputable def contactWeight (f : GasField) (d t : ℝ) (z : Cloud) : ENNReal := by
  classical
  exact if ParticlePath d 0 (rewind d t z) t z then movingWeight f d t z
    else if z ∈ noOverlap d then 0
    else if ha : ∃ a, arrives d t z a then startWeight f d ⟨z.1,ha.choose⟩ else 0

theorem contactAgrees (hd : 0 < d) (ht : 0 ≤ t) (f : GasField) :
    contactWeight f d t =ᵐ[sectorVolume d] movingWeight f d t := by
  filter_upwards [(rewindPreserving hd ht).quasiMeasurePreserving.ae (regularSectorAE hd),
    evolveRightInverse hd ht,offContactAE hd] with z hr he hz
  by_cases hu : rewind d t z ∈ noOverlap d
  · have hp : ParticlePath d 0 (rewind d t z) t z := by
      have hh := (evolveRegular hd hu hr ht).forget le_rfl
      change ParticlePath d 0 (rewind d t z) t (evolve d (rewind d t z) t) at hh
      rwa [he] at hh
    exact if_pos hp
  have ha : z ∉ noOverlap d := by
    rw [evolveOutside hu] at he
    rwa [← he]
  have hn : ¬ ∃ a, arrives d t z a := by
    rintro ⟨a,h₁,h₂⟩
    exact ha (fun i j hij => lt_of_le_of_ne (h₂.closedEnd hd i j hij) (hz i j hij).symm)
  simp [contactWeight,movingWeight,startWeight,hu,ha,hn]

theorem CloudWindow.contactEnvelope (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (t : ℝ) (z : Cloud) : contactWeight f d t z ≤ freeEnvelope d t (3/2) z := by
  have hb (v) : perturb h e v ≤ 3/2 := by
    unfold perturb
    linarith [(abs_le.mp (hw.small v)).2]
  unfold contactWeight
  split
  · rename_i hp
    exact (hw.startEnvelope (by norm_num) hb _ d).trans (freeEnvelopePath hd hp _)
  split
  · exact zero_le _
  split
  · rename_i ha
    exact (hw.startEnvelope (by norm_num) hb _ d).trans
      (freeEnvelopePath hd (ha.choose_spec.2.forget le_rfl) _)
  exact zero_le _
end P23081
