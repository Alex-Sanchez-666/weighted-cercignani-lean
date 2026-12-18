import ShellRate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem shell_moves :
    ∃ K : ℝ, 0 < K ∧ ∀ R, moves (shell plateau R) (fun x => K * marks R x) := by
  have ht : HasCompactSupport (⇑plateau) := by
    apply HasCompactSupport.intro (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    intro x hx
    by_contra he
    exact hx (Ioo_subset_Icc_self (plateauSupport he))
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ht plateauSmooth (by simp)
  obtain ⟨C,hc⟩ := ht.exists_bound_of_continuous plateauSmooth.continuous
  simp only [Real.norm_eq_abs] at hc
  let A := 9*(L:ℝ)^2+4*C^2
  have hn : 0 ≤ A := by unfold A; positivity
  let B := A+1
  have hp : 0 < B := by unfold B; positivity
  refine ⟨B,hp,?_⟩
  intro R p p' r θ hf
  let T := fun x => B*marks R x
  have hi (q : Phase 3) : 0 ≤ legRate T q :=
    mul_nonneg (mul_nonneg hp.le (marks_nonneg _ _)) (sq_nonneg _)
  have hu (q : Phase 3) (h : shell plateau R q.1 ≠ 0) :
      A * (1+‖q.2‖)^2 ≤ legRate T q := by
    have hx : q.1 ∈ ann R := plateauSupport h
    simp only [legRate,T,marks,indicator_of_mem hx,mul_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  have hz := mul_pos hf.pos hf.ang.1
  have hq : 0 ≤ unitCost r θ := by unfold unitCost; positivity
  by_cases ha : shell plateau R p.1 = 0
  · by_cases hb : shell plateau R p'.1 = 0
    · rw [ha,hb,sub_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hq (add_nonneg (hi _) (hi _))
    rw [sub_sq_comm]
    exact (shell_flight (R:=R) (p:=p') (p':=p) hl hc hz ((norm_sub_rev _ _).trans_le hf.right) hf.conserved.symm).trans
      (mul_le_mul_of_nonneg_left ((hu p' hb).trans (le_add_of_nonneg_left (hi p))) hq)
  exact (shell_flight (R:=R) (p:=p) (p':=p') hl hc hz hf.right hf.conserved).trans
    (mul_le_mul_of_nonneg_left ((hu p ha).trans (le_add_of_nonneg_right (hi p'))) hq)

end P23081.V3

