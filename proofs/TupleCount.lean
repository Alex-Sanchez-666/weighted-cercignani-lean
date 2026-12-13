import InitialReadout
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def tupleCount (d : ℝ) (s n : ℕ) : ℝ := (d^2)^s * n.descFactorial s
theorem tupleCountNonneg (d : ℝ) (s n : ℕ) : 0 ≤ tupleCount d s n := by
  unfold tupleCount
  positivity
@[simp] theorem tupleCountZero (d : ℝ) (n : ℕ) : tupleCount d 0 n = 1 := by
  simp [tupleCount]

theorem tupleCountShift (d : ℝ) (t n : ℕ) :
    tupleCount d (t+1) (n+1) = tupleCount d (t+1) n + (t+1:ℝ)*d^2*tupleCount d t n := by
  have eq : (n+1).descFactorial (t+1) = n.descFactorial (t+1) + (t+1)*n.descFactorial t := by
    rw [Nat.succ_descFactorial_succ,Nat.descFactorial_succ,← add_mul]
    by_cases ht : t ≤ n
    · rw [show n-t+(t+1) = n+1 by omega]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < t)]
      simp
  unfold tupleCount
  rw [eq,pow_succ]
  push_cast
  ring

variable {d : ℝ}
noncomputable def countTerm (d : ℝ) (s : ℕ) (u : ℕ → ℝ) (n : ℕ) :=
  probN (d^2)⁻¹ d n * (tupleCount d s n * u n)

theorem countStep (hd : 0 < d) (s : ℕ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hi : Summable (countTerm d s (fun n => u (n+1)))) :
    Summable (countTerm d (s+1) u) ∧
    ∑' n, countTerm d (s+1) u n ≤ ∑' n, countTerm d s (fun k => u (k+1)) n := by
  have he (n : ℕ) : countTerm d (s+1) u (n+1) ≤ countTerm d s (fun k => u (k+1)) n := by
    have ht := mul_le_mul_of_nonneg_right (probNrec (by positivity : 0 ≤ (d^2)⁻¹) hd.le n).2
      (mul_nonneg (sq_nonneg d) (mul_nonneg (tupleCountNonneg d s n) (hu (n+1))))
    unfold countTerm tupleCount
    unfold tupleCount at ht
    rw [Nat.succ_descFactorial_succ,pow_succ]
    push_cast at ht ⊢
    convert ht using 1
    · ring
    · field_simp
  have hs : Summable (fun n => countTerm d (s+1) u (n+1)) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (probNnonneg _ _ _)
      (mul_nonneg (tupleCountNonneg _ _ _) (hu _))) he hi
  have hj := (summable_nat_add_iff 1 (f := countTerm d (s+1) u)).mp hs
  refine ⟨hj,?_⟩
  rw [hj.tsum_eq_zero_add,show countTerm d (s+1) u 0 = 0 by simp [countTerm,tupleCount],zero_add]
  exact hs.tsum_le_tsum he hi
end P23081
