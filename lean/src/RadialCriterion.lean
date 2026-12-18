import RadialNecessity
import PolarClass
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {Λ b W : ℝ → ℝ} {γ ν H₀ : ℝ}

theorem RadialFactor.exact (h : RadialFactor d γ Λ) (hb : Angular d b)
    (hw : Radial W) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (factored Λ b) W ↔
    Below (power 2) (K (beta d b) γ) ∧ Below W (quotientCost (K (beta d b) γ)) :=
  ⟨h.necessary hb hw h₀,fun ht => h.sufficient hb hw ht.1 ht.2 H₀⟩

theorem RadialFactor.power_law (h : RadialFactor d γ Λ) (hb : PolarClass d b ν)
    (h₀ : 0 < H₀) (q : ℝ) :
    Controls {f : Density d | Gas H₀ f} (factored Λ b) (bracket q) ↔
    2 ≤ γ+ν ∧ q ≤ γ+ν-2 := by
  have hp := hb.indices.cost_index γ
  rw [h.exact hb.indices.toAngular (bracket_radial q) h₀,hp.test,(bracket_power q).back,
    (scale_quotient hp).test]
end P23081.V3

