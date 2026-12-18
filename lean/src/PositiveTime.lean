import MomentTrajectory
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def createdOrder (γ ν : ℝ) := min 2 (2*γ/(2-ν))

variable {b : ℝ → ℝ} {γ ν H₀ a M : ℝ}

lemma PolarClass.below_two (h : PolarClass d b ν) : ν < 2 := by
  rcases h with ⟨rfl,_⟩|h
  · norm_num
  exact h.range.2

lemma created_cutoff (hu : γ ≤ 2) : createdOrder γ 0 = γ := by
  unfold createdOrder
  rw [show 2*γ/(2-(0:ℝ)) = γ by ring,min_eq_right hu]

theorem created_gain (hn : ν < 2) :
    γ+ν-2+(1-ν/2)*createdOrder γ ν = if γ+ν ≤ 2 then 2*γ+ν-2 else γ := by
  have hp : 0 < 2-ν := by linarith
  unfold createdOrder
  split_ifs with h
  · rw [min_eq_right ((div_le_iff₀ hp).mpr (by linarith))]
    field_simp; ring
  · rw [min_eq_left ((le_div_iff₀ hp).mpr (by linarith))]
    ring

theorem PolarClass.positive_time (h : PolarClass d b ν)
    (hg : 0 < γ) (h₀ : 0 < H₀) (ha : 0 < a) (M : ℝ) (ht : 2 ≤ 2*γ+ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ {t₀ t : ℝ} {f : ℝ → Density d} {H : ℝ → ℝ},
      EntropyTrajectory (product γ b) f H t₀ t → H t₀ ≤ H₀ →
      (∀ x ∈ Icc t₀ t, moment a (createdOrder γ ν) (f x) ≤ ENNReal.ofReal M) →
      H t ≤ exp (-c*(t-t₀)) * H t₀ := by
  have hp : 0 < 2-ν := sub_pos.mpr h.below_two
  have he : 0 < createdOrder γ ν := lt_min (by norm_num) (by positivity)
  have hq : 0 ≤ γ+ν-2+(1-ν/2)*createdOrder γ ν := by
    rw [created_gain h.below_two]
    split_ifs <;> linarith
  have hd : -(d:ℝ) < γ := (neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt hg
  obtain ⟨c,hc,hh⟩ := (h.enlarged hd h₀ ha he (min_le_left _ _) hq M).moment_relaxation h₀
  refine ⟨c,hc,?_⟩
  intro t₀ t f H hf hi hm
  rw [mul_comm]
  exact hh hf hi hm le_rfl le_rfl hf.order

end P23081.V3

