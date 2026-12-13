import SeriesMass
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {s k r : ℕ}

noncomputable def movingWeight (f : GasField) (d t : ℝ) := startWeight f d ∘ rewind d t

theorem movingSymmetric (hd : 0 < d) (f : GasField) (t : ℝ) :
    ExchangeableWeight (movingWeight f d t) := by
  intro N z p
  exact startSnapshot hd f (rewindSnapshotEq hd t _ _ (forgetPermute p (packSector N z).2))

theorem CloudWindow.tailMass (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) (hk : 2 ≤ d^2*((k:ℝ)-r)) (s : ℕ) :
    let w := (bigSector s k).indicator (movingWeight f d t)
    let p := fun x : GasTuple s => (factorialSeries d w x).toReal
    Integrable p ∧ (∫ x, p x) ≤ 1 / (2:ℝ)^r := by
  let P := (initialEnsemble h e d).map (fun z => evolve d z t)
  let E := bigSector s k
  let w := E.indicator (movingWeight f d t)
  have hm : Measurable w := ((hw.startMeas d).comp (rewindMeas d t)).indicator (bigMeas s k)
  have hs : ExchangeableWeight w := by
    intro N z p
    by_cases hn : s+k ≤ N
    · unfold w
      rw [indicator_of_mem (show packSector N (z ∘ p) ∈ E from hn),
        indicator_of_mem (show packSector N z ∈ E from hn)]
      exact movingSymmetric hd f t N z p
    unfold w
    rw [indicator_of_notMem (show packSector N (z ∘ p) ∉ E from hn),
      indicator_of_notMem (show packSector N z ∉ E from hn)]
  have he : (sectorVolume d).withDensity w = P.restrict E := by
    unfold P w movingWeight
    rw [hw.physicalLaw hp hd ht,withDensity_indicator (bigMeas s k),← restrict_withDensity (bigMeas s k)]
  have hi : Integrable (sampleWeight d s) ((sectorVolume d).withDensity w) := by
    rw [he]; exact (hw.movingMass hp hd t s).1.integrableOn
  have ho := orderedSeriesDensity hd hm hs hi
  refine ⟨ho.int,?_⟩
  dsimp only
  rw [← ho.mass hi,he,le_div_iff₀' (by positivity),← integral_const_mul]
  obtain ⟨hj,_,hb⟩ := hw.movingMass hp hd t (s+r)
  refine le_trans ?_ ((setIntegral_le_integral hj
    (Eventually.of_forall (sampleWeightNonneg d (s+r))) (s := E)).trans hb)
  apply integral_mono_ae ((show Integrable (sampleWeight d s) (P.restrict E) by rwa [← he]).const_mul _)
    hj.integrableOn
  filter_upwards [ae_restrict_mem (bigMeas s k)] with z hz
  exact bigFactor hk z hz
end P23081
