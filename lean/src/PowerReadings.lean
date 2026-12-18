import PowerSamples
import PhysicalTesting
import VelocityReadout
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}
open Metric
variable {z : ℝ}

theorem CloudWindow.powerRestricted (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : 0 < d) (hc : PhysicalPower f T d) (hs : (s:ℝ) ≤ |log d|) :
    (∫ x : GasTuple s, |physicalSeries f d t x - restrictedProduct f t d x|) ≤
      d^diameterPower := by
  have hi := (hw.physicalDensity hp hd ht.1 s).2.int
  have hj := hw.tupleInt ht s
  refine (integral_mono (hi.sub' (hj.indicator (permittedMeas d s))).abs
    (hi.sub' hj).abs ?_).trans (hc t ht s hs)
  intro x
  change |physicalSeries f d t x - restrictedProduct f t d x| ≤ _
  by_cases hx : x ∈ permitted d s
  · simp [restrictedProduct,hx]
  simp [restrictedProduct,hx,physicalOutside hx f t]

theorem CloudWindow.powerPair (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : 0 < d) (hc : PhysicalPower f T d) (hs : 2 ≤ |log d|) :
    TwoCorrelations ((initialEnsemble h e d).map (fun z => evolve d z t)) f t d diameterPower := by
  have h₁ := hw.closeFromOne hp hd ht (hc t ht 1 (by push_cast; linarith))
  obtain ⟨hm,ho⟩ := hw.physicalDensity hp hd ht.1 2
  refine ⟨_,_,hw.seriesFirst hp hd ht.1,(hw.firstSeriesInt hp hd ht.1).2,ho,hm,?_⟩
  rw [two_mul]
  exact add_le_add h₁.error (hw.powerRestricted hp ht hd hc (by simpa using hs))

theorem CloudWindow.powerMSE (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hc : PhysicalPower f T d) (hs : 2 ≤ |log d|)
    {b : R3 → ℝ} (hb : Measurable b) (hk : ∀ v, |b v| ≤ K) :
    (∫ z, |empiricalVelocity d b z - signal (f t) t b|^2
      ∂(initialEnsemble h e d).map (fun z => evolve d z t)) ≤
      (9+4*ballCap)*K^2*d^diameterPower := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  haveI := Measure.isProbabilityMeasure_map (μ := initialEnsemble h e d) (evolveAt d t).aemeasurable
  obtain ⟨q,p,h₁,hi,ho,hm,he⟩ := hw.powerPair hp ht hd.1 hc hs
  exact hw.empiricalMSE hp ht hd diameterPowerRange h₁ hi ho hm he hb hk
end P23081
