import PowerDetection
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
open scoped Topology

def SamplingBounds (h : R3 → ℝ) (f : GasField) (T e A d : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,
    let P := initialEnsemble h e d
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let C := fun Q => samplingCost Q π₀ n
    let Pt := P.map (fun z => evolve d z t)
    let u := normalizedOne (firstSeries f d t)
    C Pt ≠ ⊤ ∧ C P ≠ ⊤ ∧
    |(C Pt).toReal - (C P).toReal - gasBudget f t| ≤
      manyRate treeRadius (T*|budgetRate A|)*bridgeScale d diameterPower ∧
    samplerInf Pt π₀ ≠ ⊤ ∧
    (∀ g : SamplerProfile, klDiv Pt (g.cloud π₀) = samplerInf Pt π₀ ↔ g.val =ᵐ[volume] u) ∧
    ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ |log d| →
      klDiv (pooledTuple (physicalSeries f d t (s := s))) (sample (profileLaw (gasSection f t)) s) ≤
        ENNReal.ofReal (fewRate treeRadius 1*bridgeScale d diameterPower) ∧
      IsProbabilityMeasure (ordinaryLaw Pt s) ∧ IsProbabilityMeasure (sample (profileLaw u) s) ∧
      eventTV (ordinaryLaw Pt s) (sample (profileLaw u) s) ≤
        ordinaryRate 1*(d^(diameterPower/2)+s*d^diameterPower)

theorem CloudWindow.samplingBounds (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (he : e ∈ Ioc 0 1) (hT : T ≤ treeWindow) (hd : d ∈ Ioc 0 (1/8:ℝ))
    (hc : PhysicalPower f T d) (hs : 2 ≤ |log d|) (hk : d^diameterPower ≤ 1/2) :
    SamplingBounds h f T e A d := by
  intro t ht
  have h1 : d ∈ Ioc 0 1 := ⟨hd.1,by linarith [hd.2]⟩
  obtain ⟨hi,hj,hm⟩ := hw.deepMany hp ht h1 diameterPowerRange (by linarith) hT ht
    (hc t ht 1 (by push_cast; linarith)) hk
  obtain ⟨ha,hb,_⟩ := hw.physicalBest hp ht h1
  refine ⟨hi,hj,hm.trans ?_,ha,hb,?_⟩
  · have hd' := hd.1
    have ht' := hw.time.pos
    have hh : T*budgetRate A*e^2 ≤ T*|budgetRate A| := by
      calc
        _ ≤ T*|budgetRate A| * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) ht'.le)
            (pow_le_one₀ he.1.le he.2) (sq_nonneg _) (by positivity)
        _ = _ := mul_one _
    apply mul_le_mul_of_nonneg_right _ (by unfold bridgeScale; positivity)
    unfold manyRate
    linarith
  intro s hl hu
  exact ⟨hw.powerFew hp ht h1 hl hu hT hc hk,
    hw.powerOrdinary hp ht h1 hl hu (by linarith [hd.2]) hc hk⟩
end P23081
