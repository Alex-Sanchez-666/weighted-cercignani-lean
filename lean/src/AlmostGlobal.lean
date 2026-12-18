import RegularRays
open MeasureTheory Set Filter
namespace P23081
variable {d : ℝ}

def GlobalFlights (d : ℝ) (z : Cloud) : Prop :=
  (∀ t y w, RegularPath d 0 z.2.1 z.2.2 t y w → ¬ SingularContact d y w) ∧
    ∀ T : ℝ, 0 < T → ∃ y w : Fin z.1 → R3,
      RegularPath d 0 z.2.1 z.2.2 T y w ∧
      RegularPath d 0 y (-w) T z.2.1 (-z.2.2) ∧ ParticlePath d 0 z T ⟨z.1,y,w⟩

theorem globalOfRegular (hd : 0 < d) {z : Cloud} (hz : z ∈ noOverlap d)
    (hr : RegularRay d (intercept 0 z.2.1 z.2.2)) : GlobalFlights d z := by
  have hs (t y w) (h : RegularPath d 0 z.2.1 z.2.2 t y w) : ¬ SingularContact d y w :=
    (h.transfer hd hr).nonsingular
  refine ⟨hs,fun T ht => ?_⟩
  obtain ⟨t,_,y,w,hf,hb,hp,he⟩ := finiteCloudFlight hd ht z hz
  have heq := he.resolve_right (hs t y w hf)
  subst t
  exact ⟨y,w,hf,hb,hp⟩

theorem regularSectorAE (hd : 0 < d) :
    ∀ᵐ z ∂sectorVolume d, RegularRay d (intercept 0 z.2.1 z.2.2) := by
  rw [sectorVolume,poissonCloud,Measure.ae_sum_iff]
  intro n
  have he : ∀ᵐ z ∂(sample volume n).map (packSector n), RegularRay d (intercept 0 z.2.1 z.2.2) := by
    apply (packEmbedding n).ae_map_iff.mpr
    filter_upwards [regularRayAE hd n] with z hz
    have heq : intercept 0 (packSector n z).2.1 (packSector n z).2.2 = z := by
      funext k; simp [packSector,intercept]
    rwa [heq]
  rw [ae_iff] at he ⊢
  rw [Measure.smul_apply,he,smul_zero]

theorem globalSectorAE (hd : 0 < d) :
    ∀ᵐ z ∂(sectorVolume d).restrict (noOverlap d), GlobalFlights d z := by
  filter_upwards [ae_restrict_mem (noOverlapMeas d),ae_restrict_of_ae (regularSectorAE hd)] with z hz hr
  exact globalOfRegular hd hz hr

theorem CloudWindow.globalFlights {h : R3 → ℝ} {e T A B : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (hd : 0 < d) :
    ∀ᵐ z ∂initialEnsemble h e d, GlobalFlights d z := by
  haveI := hw.prepared hp
  have hs : ∀ᵐ z ∂initialEnsemble h e d, z ∈ noOverlap d :=
    initiallySeparated d (preparation (perturb h e))
  filter_upwards [hs,(hw.initialVolumeAC hp d).ae_le (regularSectorAE hd)] with z hz hr
  exact globalOfRegular hd hz hr
end P23081
