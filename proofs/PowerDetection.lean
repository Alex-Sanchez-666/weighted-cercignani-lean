import PowerReadings
import ReadingsLimit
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

open scoped Topology

theorem smallDiameter :
    ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioc 0 (1/8:ℝ) ∧ 2 ≤ |log d| ∧ d^diameterPower ≤ 1/2 := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (exp_pos (-2))).filter_mono nhdsWithin_le_nhds,
    diameterSmall 1 (by norm_num : (0:ℝ) < 1/2)] with d hd h1 h2 h3
  change 0 < d at hd
  have hl := (log_lt_iff_lt_exp hd).mpr h2
  exact ⟨⟨hd,h1.le⟩,by linarith [neg_le_abs (log d)],by simpa using h3⟩

theorem physicalReadingsLimit (hp : GasProfile h) :
    ∃ U > 0, ∀ T ∈ Ioc 0 U, ∀ t ∈ Icc 0 T,
    ∀ {ι : Type} {l : Filter ι} {A B : ℝ} {d e : ι → ℝ} {f : ι → GasField},
    (∀ i, CloudWindow h T (e i) A B (f i)) →
    Tendsto d l (𝓝[>] 0) → Tendsto e l (𝓝[>] 0) →
    Tendsto (fun i => (d i)^diameterPower/(e i)^2) l (𝓝 0) →
    Tendsto (fun i => (initialEnsemble h (e i) (d i)).real
      (fourReadings (evolve (d i)) (windowAverage T) t (d i) (e i))) l (𝓝 1) := by
  obtain ⟨U,r,hU,hr,hp'⟩ := uniformPower hp
  refine ⟨U,hU.1,?_⟩
  intro T hT t ht ι l A B d e f hw hd he hs
  haveI := windowProbability hT.1
  haveI hP (i : ι) : IsProbabilityMeasure (initialEnsemble h (e i) (d i)) := by
    haveI := (hw i).prepared hp
    exact cloudProb _ (hardNormalized (by positivity) _)
  have hh : Tendsto (fun i => missRate (e i) (d i) diameterPower) l (𝓝 0) := by
    have hv := hs.const_mul (16*((9+4*ballCap)*3^2))
    rw [mul_zero] at hv
    simpa only [missRate,mul_div_assoc,mul_assoc] using hv
  apply detectionLimit hh
  filter_upwards [hd.eventually smallDiameter,hd.eventually hp',he.eventually self_mem_nhdsWithin,
    he.eventually ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)] with i hi hj hk hm
  have hc := hj T hT (e i) ⟨hk,hm.le⟩ A B (f i) (hw i)
  exact (hw i).evolvedReadings hp hk ht hi.1 diameterPowerRange (windowSupport T)
    (fun r hr => (hw i).powerPair hp ⟨hr.1.le,hr.2⟩ hi.1.1 hc hi.2.1)
end P23081
