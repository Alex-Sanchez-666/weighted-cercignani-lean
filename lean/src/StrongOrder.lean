import PositiveTime
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def strongOrder (γ ν : ℝ) := (2-γ-ν)/(1-ν/2)

variable {b : ℝ → ℝ} {ν γ η a M H₀ : ℝ}

theorem PolarClass.strong_order (h : PolarClass d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (ha : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M) :
    Controls {f : Density d | expGas H₀ a η M f} (product γ b) (fun _ => 1) ↔
    strongOrder γ ν ≤ η := by
  have hn : 0 < 1-ν/2 := by linarith [h.below_two]
  rw [show (fun _ : ℝ => (1:ℝ)) = bracket 0 by ext; simp [bracket],
    h.expo_power hg h₀ ha he hu hcap hM,strongOrder,div_le_iff₀ hn]
  constructor <;> intro h <;> linarith

lemma strong_order_soft (hn : ν < 2) : 2 < strongOrder γ ν ↔ γ < 0 := by
  rw [strongOrder,lt_div_iff₀ (show 0 < 1-ν/2 by linarith)]
  constructor <;> intro h <;> linarith

lemma gaussian_exponent_identity (γ ν : ℝ) : γ+ν-2+(1-ν/2)*2 = γ := by ring

lemma strong_order_spheres : strongOrder 1 0 = 1 := by norm_num [strongOrder]

lemma Angular.spheres (h : Angular d b) [IsFiniteMeasure (beta d b)]
    (h₀ : 0 < H₀) (ha : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M) :
    ¬ Controls {f : Density d | Gas H₀ f} (product 1 b) (fun _ => 1) ∧
    (Controls {f : Density d | expGas H₀ a η M f} (product 1 b) (fun _ => 1) ↔ 1 ≤ η) := by
  have hk : PolarClass d b 0 := Or.inl ⟨rfl,h,inferInstance⟩
  have hg : -(d:ℝ) < 1 := (neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt zero_lt_one
  rw [hk.strong_order hg h₀ ha he hu hcap hM,strong_order_spheres]
  refine ⟨?_,Iff.rfl⟩
  rw [show (fun _ : ℝ => (1:ℝ)) = bracket 0 by ext; simp [bracket],hk.sublevel_power hg h₀]
  norm_num

end P23081.V3

