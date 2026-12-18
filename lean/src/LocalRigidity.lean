import LimitInvariant
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology
open scoped NNReal
variable {K : Kernel} {f : ℕ → R3 → ℝ} {a : ℕ → Coeff} {k : ℝ}

theorem localRigidity (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (hl : ∀ n, ∃ C : ℝ≥0, LipschitzWith C (f n))
    (hf : ∀ n, EnergyUnit k (f n-mode (a n)))
    (hq : Tendsto (fun n => quadraticForm K (f n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : Coeff,
      ∀ S, IsCompact S → MeanLimit S (fun n => f (φ n)-mode (a (φ n))) (mode b) := by
  obtain ⟨φ,hφ,u,hu,hm⟩ := velocityCompact hk hl hf hq
  have hh := jumpLimitZero (f := f ∘ φ) (a := a ∘ φ) hk
    (fun n => hl (φ n)) (hq.comp hφ.tendsto_atTop) hu hm
  obtain ⟨b,rfl⟩ := (allJumpsInvariant hh).classify hu
  exact ⟨φ,hφ,b,hm⟩
end P23081
