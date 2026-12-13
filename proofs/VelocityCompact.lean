import VelocityGlue
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology Metric
open scoped NNReal
variable {K : Kernel} {k : ℝ}

theorem velocityCompact (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    {f : ℕ → R3 → ℝ} {a : ℕ → Coeff}
    (hl : ∀ n, ∃ C : ℝ≥0, LipschitzWith C (f n))
    (hf : ∀ n, EnergyUnit k (f n - mode (a n)))
    (hq : Tendsto (fun n => quadraticForm K (f n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : R3 → ℝ, Continuous u ∧
      ∀ S, IsCompact S → MeanLimit S (fun n => f (φ n) - mode (a (φ n))) u := by
  let P := fun (j : ℕ) (u : C(R3,ℝ)) (n : ℕ) =>
    ∫ x in closedBall (0:R3) (j:ℝ), ((f n - mode (a n)) x - u x)^2
  have hh (j : ℕ) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ u, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => P j u (φ (ψ n))) atTop (𝓝 0) := by
    obtain ⟨u,hu,ψ,hψ,ht⟩ := localSpinLimit hk (isCompact_closedBall (0:R3) (j:ℝ))
      (f := f ∘ φ) (a := a ∘ φ) (fun n => hl (φ n)) (fun n => hf (φ n))
      (hq.comp hφ.tendsto_atTop)
    exact ⟨⟨u,hu⟩,ψ,hψ,ht⟩
  obtain ⟨φ,hφ,ht⟩ := nestedExtraction hh
  exact ⟨φ,hφ,velocityGlue (fun n => (hf (φ n)).1) ht⟩
end P23081
