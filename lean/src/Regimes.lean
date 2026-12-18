import Bracket
open MeasureTheory Real Set
namespace P23081
variable {K : Kernel} {ν q m L : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ℝ → V}

theorem cutoffFailure (h : IntegrableOn (folded K.b) (Ioc 0 (π/2))) (hq : K.γ < q)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (hA : ContinuousOn A (Ioi 0))
    {c : ℝ} (hc : 0 < c) :
    ∃ p, RatioClass m L p ∧ Physical p ∧ Matches (profiles A) p ∧
      (∀ x y : R3, ‖x‖ = ‖y‖ → p x = p y) ∧
      D K (fun x => M x * p x) < c * E q p :=
  radialFailure (cutoffGrowth K h) le_rfl (by simpa using hq) hm hm' hl hA hc

theorem grazingFailure {B : ℝ} (hν : 0 < ν) (h₂ : ν < 2) (hb : 0 < B)
    (h : ∀ t ∈ Ioc (0:ℝ) (π/2), folded K.b t ≤ B*t^(-1-ν)) (hq : K.γ + ν < q)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (hA : ContinuousOn A (Ioi 0))
    {c : ℝ} (hc : 0 < c) :
    ∃ p, RatioClass m L p ∧ Physical p ∧ Matches (profiles A) p ∧
      (∀ x y : R3, ‖x‖ = ‖y‖ → p x = p y) ∧
      D K (fun x => M x * p x) < c * E q p :=
  radialFailure (grazingGrowth K hν h₂ hb h) hν.le hq hm hm' hl hA hc

theorem rawNecessary (ha : AngularGrowth K ν) (hn : 0 ≤ ν)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (hA : AnalyticOnNhd ℝ A (Ioi 0))
    (mass : represented A (fun _ => 1)) (kin : represented A (fun r => r^2))
    (h : ControlsRaw K m L q (profiles A)) : represented A (powerW q) ∧ q ≤ K.γ + ν := by
  obtain ⟨hr,hc⟩ := (rawCriterion hm hm' hl hA mass kin).mp h
  exact ⟨hr,thresholdNecessary ha hn hm hm' hl hA.continuousOn hc⟩
end P23081
