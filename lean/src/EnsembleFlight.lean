import NoAccumulation
open MeasureTheory Real Set Filter
namespace P23081
variable {d T : ℝ}

theorem initiallySeparated (d : ℝ) (Q : Measure R3) [IsProbabilityMeasure Q] :
    ∀ᵐ z ∂initialLaw d Q, z ∈ noOverlap d := by
  rw [initialLaw,hardConditioned,ae_iff]
  rw [Measure.smul_apply,smul_eq_mul]
  have he : {z | ¬ z ∈ noOverlap d} = (noOverlap d)ᶜ := rfl
  rw [he,Measure.restrict_apply (noOverlapMeas d).compl,compl_inter_self,measure_empty,mul_zero]

theorem finiteCloudFlight (hd : 0 < d) (ht : 0 < T) (z : Cloud) (hz : z ∈ noOverlap d) :
    ∃ t ∈ Ioc 0 T, ∃ y w : Fin z.1 → R3,
      RegularPath d 0 z.2.1 z.2.2 t y w ∧
      RegularPath d 0 y (-w) t z.2.1 (-z.2.2) ∧
      ParticlePath d 0 z t ⟨z.1,y,w⟩ ∧ (t = T ∨ SingularContact d y w) := by
  let a : GasFrame z.1 := ⟨0,z.2.1,z.2.2⟩
  have ho : Outgoing d a.pos a.vel := fun i j hij => Or.inl (hz i j hij)
  obtain ⟨t,ht',y,w,hp,he⟩ := finiteFlight (a := a) hd ht ho
  change RegularPath d 0 z.2.1 z.2.2 t y w at hp
  exact ⟨t,ht',y,w,hp,by simpa using hp.reverse t,hp.forget le_rfl,he⟩

theorem CloudWindow.finiteFlights {h : R3 → ℝ} {e A B : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (hd : 0 < d) :
    ∀ᵐ z ∂initialEnsemble h e d, ∀ U : ℝ, 0 < U →
      ∃ t ∈ Ioc 0 U, ∃ y w : Fin z.1 → R3,
        RegularPath d 0 z.2.1 z.2.2 t y w ∧
        RegularPath d 0 y (-w) t z.2.1 (-z.2.2) ∧
        ParticlePath d 0 z t ⟨z.1,y,w⟩ ∧ (t = U ∨ SingularContact d y w) := by
  haveI := hw.prepared hp
  exact (initiallySeparated d (preparation (perturb h e))).mono
    fun z hz _ ht => finiteCloudFlight hd ht z hz
end P23081
