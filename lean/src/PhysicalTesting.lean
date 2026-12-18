import SnapshotRecovery
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem movingSnapshotTesting {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ε δ t : ι → ℝ} (he : Tendsto ε l (𝓝[>] 0)) (hd : Tendsto δ l (𝓝[>] 0))
    (hpδ : ∀ i, 0 < δ i) (ht : ∀ i, 0 ≤ t i)
    {h : R3 → ℝ} (hp : GasProfile h) :
    (∀ τ : ℝ, 0 ≤ τ → Tendsto (fun i => ε i / δ i) l (𝓝 τ) →
      Tendsto (fun i => observedError (snapshotFlow (δ i) (t i)) h (ε i) (δ i)) l
        (𝓝 (normalCDF (-(τ*√(energy 0 h))/2)))) ∧
    (Tendsto (fun i => ε i / δ i) l atTop →
      Tendsto (fun i => observedError (snapshotFlow (δ i) (t i)) h (ε i) (δ i)) l (𝓝 0)) :=
  testingLimits he hd hp.smooth hp.compact hp.mass hp.informationPos
    (fun i => snapshotFlowMeas (hpδ i) (t i)) (fun i => snapshotBackMeas (hpδ i) (t i))
    (Eventually.of_forall fun i => snapshotRecovered (hpδ i) (ht i))

theorem CloudWindow.evolvedReadings {h : R3 → ℝ} {e T A B d θ t : ℝ} {f : GasField}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (he : 0 < e) (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 (1/8)) (hq : θ ∈ Ioc 0 1)
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T)
    (hc : ∀ r ∈ Ioc 0 T, TwoCorrelations
      ((initialEnsemble h e d).map (fun z => evolve d z r)) f r d θ) :
    1-4*missRate e d θ ≤ (initialEnsemble h e d).real (fourReadings (evolve d) μ t d e) := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  apply hw.detectReadings hp he ht ⟨hd.1,by linarith [hd.2]⟩ hq (evolveMeas d) hμ
  intro r hr
  rcases hr.1.eq_or_lt with h0 | h0
  · subst r
    rw [show (fun z => evolve d z 0) = id from funext (evolveZero d),Measure.map_id]
    exact hw.initialTwoCorrelations hp hd hq.2
  exact hc r ⟨h0,hr.2⟩
end P23081
