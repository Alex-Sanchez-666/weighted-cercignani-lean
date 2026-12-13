import AvailableLog
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def thirdN (a d : ℝ) := ∑' n, probN a d n * (n:ℝ)^3

theorem thirdBounds {a d : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ d) :
    Summable (fun n => probN a d n*(n:ℝ)^3) ∧ thirdN a d ≤ 6*a^3 := by
  have hp := zero_le_one.trans ha
  obtain ⟨hi,hu⟩ := secondBounds hp hd
  have hj := probNSummable hp d
  have hk := (hi.add hj).mul_left (2*a)
  have hb (n : ℕ) : probN a d (n+1)*((n+1:ℕ):ℝ)^3 ≤
      2*a*(probN a d n*(n:ℝ)^2 + probN a d n) := by
    have ht := mul_le_mul_of_nonneg_right (probNrec hp hd n).2 (sq_nonneg ((n+1:ℕ):ℝ))
    push_cast at ht ⊢
    linarith [mul_nonneg (mul_nonneg hp (probNnonneg a d n)) (sq_nonneg ((n:ℝ)-1))]
  have hs : Summable (fun n : ℕ => probN a d (n+1)*((n+1:ℕ):ℝ)^3) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (probNnonneg _ _ _) (by positivity)) hb hk
  have he : Summable (fun n => probN a d n * (n:ℝ)^3) := (summable_nat_add_iff 1).mp hs
  refine ⟨he,?_⟩
  have hv := hs.tsum_le_tsum hb hk
  rw [tsum_mul_left,hi.tsum_add hj,probNSum hp] at hv
  have hw : thirdN a d ≤ 2*a*(secondN a d+1) := by
    unfold thirdN
    rw [he.tsum_eq_zero_add]
    simpa [secondN] using hv
  have hx : secondN a d ≤ 2*a^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (meanBounds hp hd).2 hp]
  linarith [mul_le_mul_of_nonneg_left hx hp,mul_nonneg hp (show 0 ≤ a^2-1 by nlinarith)]
end P23081
