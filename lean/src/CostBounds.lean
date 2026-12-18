import RadialWeight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {Q W P D : ℝ → ℝ} {γ : ℝ}

structure CostBounds (P Q D : ℝ → ℝ) (γ : ℝ) : Prop where
  low : ∀ s, 1 ≤ s → 1 ≤ D s
  first : ∃ C : ℝ, 0 < C ∧ ∀ s, 1 ≤ s → quotientCost Q s * D s ≤ C * P s
  second : ∃ C : ℝ, 0 < C ∧ ∀ s, 1 ≤ s → quotientCost Q s ≤ C * s^γ

lemma CostBounds.fit (hb : CostBounds P Q D γ)
    (hw : Radial W) (hP : Profile P) (hQ : Profile Q) (h : Below W (quotientCost Q)) :
    ∃ k, Fits W P Q D γ k := by
  obtain ⟨x,hx,h₁⟩ := hb.first
  obtain ⟨y,hy,h₂⟩ := hb.second
  obtain ⟨c,hc,hc'⟩ := hw.global hQ h
  refine ⟨max c (max (c*x) (c*y)),lt_max_of_lt_left hc,?_,?_,?_⟩
  · intro s hs
    have hL := le_max_left (1:ℝ) s
    refine (mul_le_mul_of_nonneg_right (hc' s hs) (zero_le_one.trans (hb.low _ hL))).trans ?_
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (h₁ _ hL) hc.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (hP.pos _ hL).le
  · intro s hs
    refine (mul_le_mul_of_nonneg_right (hc' s hs) (sq_nonneg _)).trans ?_
    rw [mul_assoc,quotientCost,div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hQ.pos _ (le_max_left _ _)).le
  · intro s hs
    refine (hc' s hs).trans ((mul_le_mul_of_nonneg_left (h₂ _ (le_max_left _ _)) hc.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by positivity)

end P23081.V3

