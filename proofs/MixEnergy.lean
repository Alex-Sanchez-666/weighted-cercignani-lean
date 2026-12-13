import ShellMix
open MeasureTheory Real Set
namespace P23081
variable {n : ℕ} {r : Fin n → ℝ} (a : Fin n → ℝ)

def Separated (r : Fin n → ℝ) := ∀ i j, i < j → (r i)^2 + 1 ≤ (r j)^2

theorem mixSquare (hs : Separated r) (x : R3) :
    mix r a x ^ 2 = ∑ i, a i ^ 2 * shell plateau (r i) x ^ 2 := by
  by_cases h : ∃ i, shell plateau (r i) x ≠ 0
  · obtain ⟨i,hi⟩ := h
    have hu : ∀ j, j ≠ i → shell plateau (r j) x = 0 := by
      intro j hj
      by_contra ht
      have h₁ : x ∈ ann (r i) := plateauSupport hi
      have h₂ : x ∈ ann (r j) := plateauSupport ht
      rcases lt_or_gt_of_ne hj with h|h
      · linarith [hs j i h,h₁.1,h₂.2]
      · linarith [hs i j h,h₂.1,h₁.2]
    unfold mix
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i,mul_pow]
    all_goals simp <;> exact fun j hj => Or.inr (hu j hj)
  · push_neg at h
    simp [mix,h]

theorem mixEnergy (hs : Separated r) (q : ℝ) :
    energy q (mix r a) = ∑ i, a i ^ 2 * energy q (shell plateau (r i)) := by
  let f := fun (i : Fin n) (x : R3) => a i ^ 2 * (M x * speed x ^ q * shell plateau (r i) x ^ 2)
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) := by
    intro i _
    exact (energyIntCompact (shellSmooth plateauSmooth (r i)).continuous
      (shellCompact plateauSupport (r i)) q).const_mul _
  calc
    _ = ∫ x, ∑ i, f i x := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [f]
      rw [mixSquare a hs,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [integral_finset_sum _ hi]
      simp only [f,integral_const_mul,energy]
end P23081
