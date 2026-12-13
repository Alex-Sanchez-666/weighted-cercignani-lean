import EnsembleFlight
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def fly (t : ℝ) (z : Cloud) : Cloud :=
  ⟨z.1,drift z.2.1 z.2.2 t,z.2.2⟩

theorem flyMeas (t : ℝ) : Measurable (fly t) := by
  apply cloudMeas
  intro N
  apply (sectorMeas N).comp (f := fun z : Sector N => (drift z.1 z.2 t,z.2))
  unfold drift; fun_prop

theorem flyAdd (s t : ℝ) (z : Cloud) : fly s (fly t z) = fly (t+s) z := by
  have he : drift (drift z.2.1 z.2.2 t) z.2.2 s = drift z.2.1 z.2.2 (t+s) := by
    funext i; unfold drift; module
  simp only [fly,he]

theorem flyInverse (t : ℝ) (z : Cloud) : fly (-t) (fly t z) = z := by
  rw [flyAdd,add_neg_cancel]
  have hz : drift z.2.1 z.2.2 0 = z.2.1 := by funext i; simp [drift]
  simp [fly,hz]

theorem flyPreserving (d t : ℝ) : MeasurePreserving (fly t) (sectorVolume d) (sectorVolume d) := by
  refine ⟨flyMeas t,?_⟩
  rw [sectorVolume,poissonCloud,Measure.map_sum (flyMeas t).aemeasurable]
  congr 1
  funext N
  let g := fun (z : GasTuple N) i => travel 0 t (z i)
  have hg : MeasurePreserving g (sample volume N) (sample volume N) :=
    measurePreserving_pi (fun _ : Fin N => volume) (fun _ => volume)
      (f := fun _ => travel 0 t) (fun _ => travelPreserving 0 t)
  have he : fly t ∘ packSector N = packSector N ∘ g := by
    funext z
    simp [fly,packSector,g,travel,back]; rfl
  rw [Measure.map_smul,Measure.map_map (flyMeas t) (packSectorMeas N),he,
    ← Measure.map_map (packSectorMeas N) hg.measurable,hg.map_eq]
end P23081
