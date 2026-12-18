import ShellDecay
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081
variable {n : ℕ} (r a : Fin n → ℝ)

noncomputable def mix (x : R3) := ∑ i, a i * shell plateau (r i) x

theorem mixSmooth : ContDiff ℝ ∞ (mix r a) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (shellSmooth plateauSmooth (r i)))

theorem mixCompact : HasCompactSupport (mix r a) := by
  apply HasCompactSupport.intro (isCompact_iUnion (fun i =>
    (shellCompact plateauSupport (r i)).isCompact))
  intro x hx
  apply Finset.sum_eq_zero
  intro i _
  have h : shell plateau (r i) x = 0 := by
    by_contra he
    exact hx (mem_iUnion.mpr ⟨i,subset_tsupport _ he⟩)
  rw [h,mul_zero]

theorem mixInc (z : Phase) : inc (mix r a) z =
    ∑ i, a i * inc (shell plateau (r i)) z := by
  simp only [inc,mix,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem mixForm (K : Kernel) : quadraticForm K (mix r a) ≤
    (n:ℝ) * ∑ i, (a i)^2 * quadraticForm K (shell plateau (r i)) := by
  let f := fun (i : Fin n) (z : Phase) => a i ^ 2 * (inc (shell plateau (r i)) z ^ 2 / 4)
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) (collisionMeasure K) := by
    intro i _
    obtain ⟨_,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (shellCompact plateauSupport (r i))
      (shellSmooth plateauSmooth (r i)) (by simp)
    exact (formInt K hl).const_mul _
  obtain ⟨_,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (mixCompact r a)
    (mixSmooth r a) (by simp)
  calc
    _ ≤ ∫ z, (n:ℝ) * ∑ i, f i z ∂collisionMeasure K := by
      apply integral_mono (formInt K hl) ((integrable_finset_sum _ hi).const_mul _)
      intro z
      dsimp only [f]
      rw [mixInc]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
        (fun i => a i * inc (shell plateau (r i)) z)
      simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_one,mul_pow] at h
      simp only [← mul_div_assoc,← Finset.sum_div]
      exact div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum _ hi]
      simp only [f, integral_const_mul,quadraticForm]
end P23081
