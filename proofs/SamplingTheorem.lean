import PowerCost
import InitialBaseline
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

def InitialSamplingBounds (h : R3 → ℝ) (f : GasField) (e d : ℝ) : Prop :=
  let C := samplingCost (initialEnsemble h e d) (countLaw (d^2)⁻¹ d) (meanN (d^2)⁻¹ d)
  let G := profileLaw (normalizedOne (firstProfile f d))
  C ≠ ⊤ ∧ |C.toReal-d/(12*√π)| ≤ baselineError*d^2 ∧
    klDiv (countLaw (d^2)⁻¹ d) (poissonLaw (d^2)⁻¹) ≤ ENNReal.ofReal countCostConst ∧
    IsProbabilityMeasure G ∧
    klDiv G (profileLaw (gasSection f 0)) ≤ ENNReal.ofReal (2*(excludedCoeff*d)^2)

theorem CloudWindow.initialSamplingBounds (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) : InitialSamplingBounds h f e d := by
  obtain ⟨h1,h2⟩ := hw.initialBaseline hp hd
  have h3 := hw.firstKL hp hd
  rw [← hw.firstMass hp hd] at h3
  exact ⟨h1,h2,countKL hd,h3⟩

theorem samplingTheorem (hp : GasProfile h) :
    ∃ T r A B : ℝ, 0 < T ∧ 0 < r ∧ 0 < A ∧ 0 < B ∧
      (∀ e ∈ Ioc 0 r, ∃ f, CloudWindow h T e A B f) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ e ∈ Ioc 0 r, ∀ f, CloudWindow h T e A B f →
        PhysicalPower f T d ∧ InitialSamplingBounds h f e d ∧ SamplingBounds h f T e A d ∧
        ∀ t ∈ Icc 0 T, ∀ b : R3 → ℝ, Measurable b → ∀ K : ℝ, (∀ v, |b v| ≤ K) →
          (∫ z, |empiricalVelocity d b z - signal (f t) t b|^2
            ∂(initialEnsemble h e d).map (fun z => evolve d z t)) ≤
            (9+4*ballCap)*K^2*d^diameterPower := by
  obtain ⟨U,δ,A,B,hU,hδ,hA,hB,hw⟩ := cloudWindowExists hp
  obtain ⟨V,r,hV,hr,hp'⟩ := uniformPower hp
  have hT := lt_min hU hV.1
  refine ⟨min U V,min δ (min r 1),A,B,hT,lt_min hδ (lt_min hr zero_lt_one),hA,hB,?_,?_⟩
  · intro e he
    exact hw _ ⟨hT,min_le_left _ _⟩ e ⟨he.1,(le_min_iff.mp he.2).1⟩
  filter_upwards [smallDiameter,hp'] with d hd hh
  intro e he f hf
  have he' := le_min_iff.mp (le_min_iff.mp he.2).2
  have hc := hh _ ⟨hT,min_le_right _ _⟩ e ⟨he.1,he'.1⟩ A B f hf
  have h1 : d ∈ Ioc 0 1 := ⟨hd.1.1,by linarith [hd.1.2]⟩
  exact ⟨hc,hf.initialSamplingBounds hp h1,hf.samplingBounds hp ⟨he.1,he'.2⟩
    ((min_le_right _ _).trans hV.2) hd.1 hc hd.2.1 hd.2.2,
    fun _ ht _ hb _ hk => hf.powerMSE hp ht h1 hc hd.2.1 hb hk⟩
end P23081
