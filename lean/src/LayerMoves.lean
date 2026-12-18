import ShellMoves
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {N : ℕ} {K : ℝ} {s a : Fin N → ℝ}

def layout (K : ℝ) (s a : Fin N → ℝ) (x : R3) :=
  (N:ℝ)*K * ∑ i, a i^2 * marks (s i) x

@[fun_prop] lemma layout_meas (K : ℝ) (s a : Fin N → ℝ) : Measurable (layout K s a) := by
  unfold layout
  exact measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ =>
    measurable_const.mul (measurable_const.indicator (annMeas (s i)))))

lemma layout_pos (hk : 0 < K) (s a : Fin N → ℝ) (x : R3) : 0 ≤ layout K s a x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (marks_nonneg _ _))

theorem layout_moves (h : ∀ R, moves (shell plateau R) (fun x => K * marks R x))
    (s a : Fin N → ℝ) : moves (mix s a) (layout K s a) := by
  intro p p' r θ hf
  have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1:ℝ))
    (fun i => a i * (shell plateau (s i) p.1 - shell plateau (s i) p'.1))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,mul_pow] at hb
  rw [mix,mix,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine hb.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (h (s i) hf) (sq_nonneg (a i)))) (Nat.cast_nonneg N)).trans_eq ?_)
  simp only [legRate,layout,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring

end P23081.V3

