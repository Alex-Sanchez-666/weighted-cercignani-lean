import TupleCount
open MeasureTheory Real Set Filter
namespace P23081
variable {d : ℝ}
theorem tupleMeanUpper (hd : 0 < d) (s : ℕ) :
    Summable (countTerm d s (fun _ => 1)) ∧
    (∑' n, countTerm d s (fun _ => 1) n) ≤ 1 := by
  induction s with
  | zero =>
    rw [show countTerm d 0 (fun _ => 1) = probN (d^2)⁻¹ d by funext n; simp [countTerm]]
    simpa [countTerm] using And.intro (probNSummable (by positivity : 0 ≤ (d^2)⁻¹) d)
      (probNSum (by positivity : 0 ≤ (d^2)⁻¹) d).le
  | succ s ih =>
    obtain ⟨hi,hb⟩ := countStep hd s (u := fun _ => 1) (fun _ => zero_le_one) ih.1
    exact ⟨hi,hb.trans ih.2⟩

theorem tupleMixed (hd : 0 < d) (r s t : ℕ) (ht : t ≤ r) :
    Summable (countTerm d s (tupleCount d t)) ∧
    (∑' n, countTerm d s (tupleCount d t) n) ≤ (1+r*d^2)^s := by
  induction s generalizing t with
  | zero =>
    rw [show countTerm d 0 (tupleCount d t) = countTerm d t (fun _ => 1) by funext n; simp [countTerm],pow_zero]
    exact tupleMeanUpper hd t
  | succ s ih =>
    cases t with
    | zero =>
      have hh : (1:ℝ) ≤ (1+r*d^2)^(s+1) := one_le_pow₀ (by simp; positivity)
      rw [show tupleCount d 0 = fun _ => 1 by funext n; simp]
      exact And.intro (tupleMeanUpper hd (s+1)).1 ((tupleMeanUpper hd (s+1)).2.trans hh)
    | succ t =>
      obtain ⟨hi,hb⟩ := ih (t+1) ht
      obtain ⟨hj,hc⟩ := ih t (by omega)
      let c := (t+1:ℝ)*d^2
      have he : countTerm d s (fun k => tupleCount d (t+1) (k+1)) =
          fun n => countTerm d s (tupleCount d (t+1)) n + c * countTerm d s (tupleCount d t) n := by
        funext n
        unfold countTerm c
        simp only [tupleCountShift]
        ring
      have hv := hi.add (hj.mul_left c)
      obtain ⟨ha,hu⟩ := countStep hd s (tupleCountNonneg d (t+1)) (he.symm ▸ hv)
      refine ⟨ha,hu.trans ?_⟩
      rw [he,hi.tsum_add (hj.mul_left c),tsum_mul_left,pow_succ]
      have hl : c ≤ r*d^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg d)
      have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ c by unfold c; positivity)
      linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (1+r*d^2)^s by positivity)]

theorem tupleSecond (hd : 0 < d) (s : ℕ) (Q : Measure R3) [IsProbabilityMeasure Q] :
    Integrable (fun z : Cloud => (tupleCount d s z.1)^2) (initialLaw d Q) ∧
    (∫ z : Cloud, (tupleCount d s z.1)^2 ∂initialLaw d Q) ≤ exp ((s:ℝ)^2*d^2) := by
  obtain ⟨hi,hb⟩ := tupleMixed hd s s s le_rfl
  obtain ⟨hj,he⟩ := countObservable Q (by positivity : 0 ≤ (d^2)⁻¹) (d := d)
    (F := fun n => tupleCount d s n ^ 2) (fun _ => sq_nonneg _) (by simp only [sq (tupleCount d s _)]; exact hi)
  refine ⟨hj,he.trans_le ?_⟩
  simp only [sq (tupleCount d s _)]
  apply hb.trans
  rw [show (s:ℝ)^2*d^2 = s*(s*d^2) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (s*d^2)]) _
end P23081
