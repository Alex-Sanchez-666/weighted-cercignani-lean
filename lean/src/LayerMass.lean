import LayerMoves
import StandardThree
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {N : ℕ} {K : ℝ} {s a : Fin N → ℝ}

lemma marks_int (r : ℝ) : Integrable (fun x : R3 => maxwell x * marks r x) := by
  convert (M_int (d:=3)).indicator (annMeas r) using 1
  funext x
  by_cases h : x ∈ ann r <;> simp [marks,h]

theorem layout_int (s a : Fin N → ℝ) (K : ℝ) :
    Integrable (fun x : R3 => maxwell x * layout K s a x) := by
  have hh := (integrable_finset_sum Finset.univ fun i _ =>
    (marks_int (s i)).const_mul (a i^2)).const_mul ((N:ℝ)*K)
  simpa only [layout,mul_left_comm (maxwell _), Finset.mul_sum] using hh

theorem layout_mass (hs : Separated s) (hr : ∀ i, 1 ≤ s i) (a : Fin N → ℝ) (hk : 0 < K) :
    (∫ x, maxwell x * layout K s a x) ≤ (N:ℝ)*K*(8*exp 1)*energy 0 (mix s a) := by
  simp only [layout,mul_left_comm (maxwell _), Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => ((marks_int (s i)).const_mul _).const_mul _),
    mixEnergy _ hs, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [integral_const_mul,integral_const_mul]
  have hu := mul_le_mul_of_nonneg_left (shell_ann_le (hr i))
    (by positivity : 0 ≤ (N:ℝ)*K*a i^2)
  linarith only [hu]

theorem layout_positive (hs : Separated s) (hr : ∀ i, 1 ≤ s i) (ha : a ≠ 0) :
    0 < energy 0 (mix s a) := by
  have he : ∃ i, a i ≠ 0 := by by_contra! h; exact ha (funext h)
  obtain ⟨i,hi⟩ := he
  rw [mixEnergy _ hs]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (shellEnergyPos (hr j) _).le)
    ⟨i,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hi) (shellEnergyPos (hr i) _)⟩

end P23081.V3

