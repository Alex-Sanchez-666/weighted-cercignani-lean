import UniformPower
import DeepSampling
import OrdinaryTV
import PhysicalBest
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

open InformationTheory

theorem CloudWindow.powerFew (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ |log d|)
    (hT : T ≤ treeWindow) (hc : PhysicalPower f T d) (hk : d^diameterPower ≤ 1/2) :
    klDiv (pooledTuple (physicalSeries f d t (s := s))) (sample (profileLaw (gasSection f t)) s) ≤
      ENNReal.ofReal (fewRate treeRadius 1*bridgeScale d diameterPower) := by
  obtain ⟨hm,ho⟩ := hw.physicalDensity hp hd.1 ht.1 s
  exact hw.pathTupleKL hp ht hd diameterPowerRange hs hs' treeRadiusOne (evolveAt d t)
    ((hw.evolved hp hd.1).mono fun _ hz => hz t ht.1) ho hm
    (hw.deepCeiling hp hd.1 hT ht s) (by simpa using hc t ht s hs') (by simpa using hk)

theorem CloudWindow.powerOrdinary (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ |log d|)
    (hu : d ≤ 1/4) (hc : PhysicalPower f T d) (hk : d^diameterPower ≤ 1/2) :
    let P := (initialEnsemble h e d).map (fun z => evolve d z t)
    let Q := sample (profileLaw (normalizedOne (firstSeries f d t))) s
    IsProbabilityMeasure (ordinaryLaw P s) ∧ IsProbabilityMeasure Q ∧
      eventTV (ordinaryLaw P s) Q ≤ ordinaryRate 1*(d^(diameterPower/2)+s*d^diameterPower) := by
  haveI := hw.prepared hp
  have h1 := hw.closeFromOne hp hd.1 ht (hc t ht 1 (by exact_mod_cast
    (show (1:ℝ) ≤ |log d| from le_trans (by exact_mod_cast hs) hs')))
  have hn (z : GasState) : 0 ≤ gasSection f t z := by
    have := freePositive t z.1 z.2
    exact le_trans (by positivity) (hw.lower t ht z.1 z.2)
  exact ordinaryTV hd diameterPowerRange hu hs hs' (preparation (perturb h e)) (evolveAt d t)
    (Eventually.of_forall fun _ => rfl) hn (hw.sectionInt ht) (hw.unitMass hp ht)
    (hw.physicalDensity hp hd.1 ht.1 s).2 (by rw [one_mul]; exact hc t ht s hs')
    h1.nonneg (hw.firstSeriesInt hp hd.1 ht.1).2 (by simpa using h1.error) (by simpa using hk)
end P23081
