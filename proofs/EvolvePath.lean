import MeasuredFlight
open MeasureTheory Real Set Filter
namespace P23081
variable {d t : ℝ}

theorem evolveRegular (hd : 0 < d) {z : Cloud} (hz : z ∈ noOverlap d)
    (hr : RegularRay d (intercept 0 z.2.1 z.2.2)) (ht : 0 ≤ t) :
    RegularPath d 0 z.2.1 z.2.2 t (evolve d z t).2.1 (evolve d z t).2.2 := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    have hs : ∀ u ∈ Icc 0 ((0:ℝ)-0), ClosedGas d (drift z.2.1 z.2.2 u) := by
      intro u hu i j hij
      have hu' : u = 0 := by linarith [hu.1,hu.2]
      simpa [hu',drift] using (hz i j hij).le
    have hh := RegularPath.flight z.2.1 z.2.2 (le_refl (0:ℝ)) hs (by
      intro u hu; exfalso; linarith [hu.1,hu.2])
    have heq : drift z.2.1 z.2.2 ((0:ℝ)-0) = z.2.1 := by funext i; simp [drift]
    rw [heq] at hh
    change RegularPath d 0 z.2.1 z.2.2 0 (sectorEvolve d z.1 (z.2,0)).1 (sectorEvolve d z.1 (z.2,0)).2
    rw [(sectorSpec d z.1).2.2 _ (by rintro ⟨l,_,h⟩; exact lt_irrefl (0:ℝ) h.duration)]
    exact hh
  obtain ⟨l,hl⟩ := regularCode hd hz hr hp
  obtain ⟨k,⟨_,hk⟩,he⟩ := (sectorSpec d z.1).2.1 (z.2,t) ⟨l,hz,hl⟩
  change RegularPath d 0 z.2.1 z.2.2 t (sectorEvolve d z.1 (z.2,t)).1 (sectorEvolve d z.1 (z.2,t)).2
  rw [he]
  exact hk.path

theorem evolveAC (hd : 0 < d) (ht : 0 ≤ t) :
    (sectorVolume d).map (fun z => evolve d z t) ≪ sectorVolume d := by
  intro S hs
  let E := toMeasurable (sectorVolume d) S
  have he : sectorVolume d E = 0 := (measure_toMeasurable S).trans hs
  have hp : ∀ᵐ z ∂sectorVolume d, z ∉ E := by simpa [ae_iff] using he
  have hh : ∀ᵐ z ∂sectorVolume d, evolve d z t ∉ E := by
    filter_upwards [hp,regularSectorAE hd,endpointAE hd t hp] with z hz hr hu
    by_cases h : z ∈ noOverlap d
    · exact hu _ _ (evolveRegular hd h hr ht)
    rwa [evolveOutside h]
  apply measure_mono_null (subset_toMeasurable (sectorVolume d) S)
  rw [Measure.map_apply (evolveAt d t) (measurableSet_toMeasurable _ _)]
  simpa only [ae_iff,not_not,preimage,E] using hh

theorem CloudWindow.evolved {h : R3 → ℝ} {e T A B : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (hd : 0 < d) :
    ∀ᵐ z ∂initialEnsemble h e d, ∀ t : ℝ, 0 ≤ t → ParticlePath d 0 z t (evolve d z t) := by
  haveI := hw.prepared hp
  have hs : ∀ᵐ z ∂initialEnsemble h e d, z ∈ noOverlap d :=
    initiallySeparated d (preparation (perturb h e))
  filter_upwards [hs,(hw.initialVolumeAC hp d).ae_le (regularSectorAE hd)] with z hz hr
  exact fun t ht => (evolveRegular hd hz hr ht).forget le_rfl
end P23081
