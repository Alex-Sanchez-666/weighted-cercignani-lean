import SectorJacobian
open MeasureTheory Set Filter
namespace P23081
variable {d t : ℝ}

theorem tuplePreserving (hd : 0 < d) (ht : 0 ≤ t) (N : ℕ) :
    MeasurePreserving (evolveTuple d t) (sample volume N) (sample volume N) := by
  let μ := sample (volume : Measure GasState) N
  let F := evolveTuple d t (N := N)
  let G := rewindTuple d t (N := N)
  let J := fun (z : GasTuple N) i => ((z i).1,-(z i).2)
  have hn : MeasurePreserving (fun x : R3 => -x) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have hj : MeasurePreserving J μ μ :=
    measurePreserving_pi (fun _ : Fin N => volume) (fun _ => volume)
      (f := fun _ => Prod.map id (fun x : R3 => -x)) (fun _ => (MeasurePreserving.id _).prod hn)
  have hf : Measurable F := evolveTupleMeas d t N
  have hg : Measurable G := rewindTupleMeas d t N
  have hl : μ.map F ≤ μ := tupleVolumeLe hd ht N
  have hb : μ.map G ≤ μ := by
    rw [show G = J ∘ F ∘ J from rfl,← Measure.map_map hj.measurable (hf.comp hj.measurable),
      ← Measure.map_map hf hj.measurable,hj.map_eq]
    exact (Measure.map_mono hl hj.measurable).trans_eq hj.map_eq
  have he : F ∘ G =ᵐ[μ] id := by
    filter_upwards [(sectorAEiff hd).mp (evolveRightInverse hd ht) N] with z hz
    exact (packEmbedding N).injective hz
  have hh := Measure.map_mono hb hf
  rw [Measure.map_map hf hg,Measure.map_congr he,Measure.map_id] at hh
  exact ⟨hf,le_antisymm hl hh⟩

theorem evolvePreserving (hd : 0 < d) (ht : 0 ≤ t) :
    MeasurePreserving (fun z => evolve d z t) (sectorVolume d) (sectorVolume d) := by
  refine ⟨evolveAt d t,?_⟩
  rw [sectorVolume,poissonCloud,Measure.map_sum (evolveAt d t).aemeasurable]
  congr 1
  funext N
  have he : (fun z => evolve d z t) ∘ packSector N = packSector N ∘ evolveTuple d t := rfl
  rw [Measure.map_smul,Measure.map_map (evolveAt d t) (packSectorMeas N),he,
    ← Measure.map_map (packSectorMeas N) (evolveTupleMeas d t N),(tuplePreserving hd ht N).map_eq]

theorem rewindPreserving (hd : 0 < d) (ht : 0 ≤ t) :
    MeasurePreserving (rewind d t) (sectorVolume d) (sectorVolume d) :=
  (turnPreserving d).comp ((evolvePreserving hd ht).comp (turnPreserving d))
end P23081
