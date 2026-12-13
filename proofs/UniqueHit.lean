import HitEvent
open MeasureTheory Real Set Metric Filter
namespace P23081
noncomputable def clearSet (d : ℝ) (y : R3) (n : ℕ) := allowed d n \ hit d (2*d) y n

theorem clearMeas (d : ℝ) (y : R3) (n : ℕ) : MeasurableSet (clearSet d y n) :=
  (allowedMeas _ _).diff (hitMeas _ _ _ _)

variable {n : ℕ} {d : ℝ} {y : R3} {i : Fin (n+1)} {x : Fin (n+1) → R3}
theorem otherFar (hx : x ∈ hitBox d y (clearSet d y n) i) (j : Fin (n+1)) (hj : j ≠ i) :
    2*d < ‖y-x j‖ := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  exact lt_of_not_ge fun h => hx.2.2 ⟨hx.2.1,k,h⟩

theorem singleHitAllowed (hx : x ∈ hitBox d y (clearSet d y n) i) : x ∈ hit d d y (n+1) := by
  have hf (j : Fin (n+1)) (hj : j ≠ i) : d < ‖x i-x j‖ := by
    have hh := norm_add_le (y-x i) (x i-x j)
    rw [sub_add_sub_cancel] at hh
    linarith [otherFar hx j hj,hx.1]
  refine ⟨?_,i,hx.1⟩
  intro j k hjk
  by_cases hj : j = i
  · subst j; exact hf k hjk.symm
  by_cases hk : k = i
  · subst k; rw [norm_sub_rev]; exact hf j hj
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hk
  exact hx.2.1 u v (fun he => hjk (congrArg i.succAbove he))

theorem hitLower (hd : 0 ≤ d) (y : R3) (n : ℕ) :
    (n+1:ℝ)*maxwellLaw.real (closedBall y d)*(available d n-hitProb d (2*d) y n) ≤
      hitProb d d y (n+1) := by
  let U := hitBox d y (clearSet d y n)
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have hu : ‖y-x j‖ ≤ d := hy.1
    linarith [otherFar hx j hij.symm]
  have hs : (⋃ i, U i) ⊆ hit d d y (n+1) :=
    iUnion_subset fun _ _ hx => singleHitAllowed hx
  have hm := measureReal_mono (μ := sample maxwellLaw (n+1)) hs
  rw [measureReal_iUnion_fintype hdis (hitBoxMeas (clearMeas d y n))] at hm
  have he : (sample maxwellLaw n).real (clearSet d y n) = available d n-hitProb d (2*d) y n :=
    measureReal_diff (fun _ hx => hx.1) (hitMeas _ _ _ _)
  simp only [U,hitBoxMass (clearMeas d y n),he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc] at hm
  exact hm
end P23081
