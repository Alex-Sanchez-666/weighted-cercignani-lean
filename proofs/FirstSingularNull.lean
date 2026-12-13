import GenericFlight
open MeasureTheory Set Filter
namespace P23081
variable {d : ℝ}

def CleanRay (d : ℝ) (z : Cloud) : Prop :=
  ∀ t : ℝ, ¬ SingularContact d (drift z.2.1 z.2.2 t) z.2.2

theorem sectorGenericFlight (hd : 0 < d) : ∀ᵐ z ∂sectorVolume d, CleanRay d z := by
  rw [sectorVolume,poissonCloud,Measure.ae_sum_iff]
  intro n
  have he : ∀ᵐ z ∂(sample volume n).map (packSector n), CleanRay d z :=
    (packEmbedding n).ae_map_iff.mpr (genericFlight hd n)
  rw [ae_iff] at he ⊢
  rw [Measure.smul_apply,he,smul_zero]

theorem CloudWindow.initialVolumeAC {h : R3 → ℝ} {e T A B : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (d : ℝ) :
    initialEnsemble h e d ≪ sectorVolume d := by
  haveI := hw.prepared hp
  rw [initialEnsemble,hardConditioned,← hw.initialReference hp d]
  intro E hE
  have hn : kineticRef (sectorVolume d) (gasSection f 0) E = 0 :=
    withDensity_absolutelyContinuous _ _ hE
  rw [Measure.smul_apply,Measure.restrict_le_self.absolutelyContinuous hn,smul_zero]

theorem CloudWindow.initialGenericFlight {h : R3 → ℝ} {e T A B : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (hd : 0 < d) :
    ∀ᵐ z ∂initialEnsemble h e d, CleanRay d z :=
  (hw.initialVolumeAC hp d).ae_le (sectorGenericFlight hd)

theorem CleanRay.firstStep {z : Cloud} (h : CleanRay d z) (hs : z ∈ noOverlap d)
    (hd : 0 < d) {T : ℝ} (ht : 0 < T) :
    RegularPath d 0 z.2.1 z.2.2 T (drift z.2.1 z.2.2 T) z.2.2 ∨
      ∃ t ∈ Ioo 0 T, ∃ w i j n, BinaryHit d (drift z.2.1 z.2.2 t) z.2.2 w i j n ∧
        RegularPath d 0 z.2.1 z.2.2 t (drift z.2.1 z.2.2 t) w ∧
        Outgoing d (drift z.2.1 z.2.2 t) w := by
  have ho : Outgoing d z.2.1 z.2.2 := fun i j hij => Or.inl (hs i j hij)
  obtain ⟨t,ht',hc,he⟩ := ho.firstFlight ht
  have hr : RegularPath d 0 z.2.1 z.2.2 t (drift z.2.1 z.2.2 t) z.2.2 := by
    have hh := RegularPath.flight (d := d) z.2.1 z.2.2 ht'.1.le
    simp only [sub_zero] at hh
    exact hh (flightClosure ht'.1 hc) hc
  by_cases hl : t = T
  · subst t; exact Or.inl hr
  obtain ⟨w,i,j,n,hb⟩ := (resolveContact hd (flightClosure ht'.1 hc t ⟨ht'.1.le,le_rfl⟩)
    (he.resolve_left hl) (fun _ _ hij eq => contactSign ht'.1 hc hij eq)).resolve_left (h t)
  exact Or.inr ⟨t,⟨ht'.1,lt_of_le_of_ne ht'.2 hl⟩,w,i,j,n,hb,.trans hr (.hit hb),hb.outgoing hd⟩
end P23081
