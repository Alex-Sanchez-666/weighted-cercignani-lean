import CountWeights
open MeasureTheory Real Set
namespace P23081
variable {a d : ℝ}

theorem firstSum (ha : 0 ≤ a) (hd : 0 ≤ d) :
    Summable (fun n => probN a d n * (n:ℝ)) := by
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (probNnonneg _ _ _) (Nat.cast_nonneg _))
    (fun n => (probNrec ha hd n).2) ((probNSummable ha d).mul_left a)

theorem meanBounds (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a - a^2*(excludedCoeff*d^3) ≤ meanN a d ∧ meanN a d ≤ a := by
  have hi := firstSum ha hd
  have hj := (summable_nat_add_iff 1).mpr hi
  have hk := (probNSummable ha d).mul_left a
  have hm := hi.mul_left (a*(excludedCoeff*d^3))
  have hu := hj.tsum_le_tsum (fun n => (probNrec ha hd n).2) hk
  have hl := (hk.sub hm).tsum_le_tsum (fun n => (probNrec ha hd n).1) hj
  have he : meanN a d = ∑' n, probN a d (n+1) * ((n+1:ℕ):ℝ) := by
    simpa using hi.tsum_eq_zero_add
  rw [← he,tsum_mul_left,probNSum ha,mul_one] at hu
  rw [← he,hk.tsum_sub hm,tsum_mul_left,probNSum ha,mul_one,tsum_mul_left] at hl
  change a - a*(excludedCoeff*d^3)*meanN a d ≤ meanN a d at hl
  have hc : 0 ≤ a*(excludedCoeff*d^3) := by have := excludedPos; positivity
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hu hc],hu⟩

noncomputable def secondN (a d : ℝ) := ∑' n, probN a d n * (n:ℝ)^2

theorem secondBounds (ha : 0 ≤ a) (hd : 0 ≤ d) :
    Summable (fun n => probN a d n * (n:ℝ)^2) ∧ secondN a d ≤ a * (meanN a d + 1) := by
  have hi := firstSum ha hd
  have hj := probNSummable ha d
  have hk := (hi.add hj).mul_left a
  have hb (n : ℕ) : probN a d (n+1) * ((n+1:ℕ):ℝ)^2 ≤
      a * (probN a d n * n + probN a d n) := by
    have ht := mul_le_mul_of_nonneg_right (probNrec ha hd n).2 (Nat.cast_nonneg (α := ℝ) (n+1))
    push_cast at ht ⊢
    linarith
  have hs : Summable (fun n : ℕ => probN a d (n+1) * ((n+1:ℕ):ℝ)^2) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (probNnonneg _ _ _) (sq_nonneg _)) hb hk
  have he : Summable (fun n => probN a d n * (n:ℝ)^2) := (summable_nat_add_iff 1).mp hs
  refine ⟨he,?_⟩
  have hu := hs.tsum_le_tsum hb hk
  rw [tsum_mul_left,hi.tsum_add hj,probNSum ha] at hu
  unfold secondN
  rw [he.tsum_eq_zero_add]
  simpa [meanN] using hu
end P23081
