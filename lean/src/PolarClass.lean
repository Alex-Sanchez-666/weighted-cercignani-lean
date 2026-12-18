import KernelOrder
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def PolarClass (d : ℕ) (b : ℝ → ℝ) (ν : ℝ) :=
  (ν = 0 ∧ Angular d b ∧ IsFiniteMeasure (beta d b)) ∨ PowerAngular d b ν

variable {b : ℝ → ℝ} {ν γ H₀ a M η : ℝ} {B : Kernel}

lemma PolarClass.indices (h : PolarClass d b ν) : CountLaw d b ν := by
  rcases h with ⟨rfl,hb,hm⟩|h
  · exact hb.finite_law
  exact h.count_law

theorem PolarClass.sublevel_power (h : PolarClass d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (q : ℝ) :
    Controls {f : Density d | Gas H₀ f} (product γ b) (bracket q) ↔
    2 ≤ γ+ν ∧ q ≤ γ+ν-2 :=
  h.indices.sublevel_power hg h₀ q

theorem PolarClass.same_order (h : PolarClass d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (q : ℝ) (hm : Measurable (uncurry B))
    (hB : sameOrder (product γ b) B) :
    Controls {f : Density d | Gas H₀ f} B (bracket q) ↔
    2 ≤ γ+ν ∧ q ≤ γ+ν-2 := by
  haveI : NeZero d := ⟨by have := h.indices.dim; omega⟩
  obtain ⟨c,C,hc,hC,hl,hu⟩ := hB
  have hp := product_meas h.indices.meas γ
  rw [← h.sublevel_power hg h₀ q]
  exact ⟨hu.controls hC hm hp (fun _ hf => hf.meas),
    hl.controls hc hp hm (fun _ hf => hf.meas)⟩

theorem PolarClass.expo_power (h : PolarClass d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M)
    (q : ℝ) :
    Controls {f : Density d | expGas H₀ a η M f} (product γ b) (bracket q) ↔
    q ≤ γ+ν-2+(1-ν/2)*η :=
  h.indices.expo_power hg h₀ hx he hu hcap hM q

end P23081.V3

