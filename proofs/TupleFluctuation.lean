import TupleMoments
open MeasureTheory Real Set Filter
namespace P23081

theorem logCountScale {d : ℝ} (hd : d ∈ Ioc 0 1) {s : ℕ} (hs : (s:ℝ) ≤ |log d|) :
    (s:ℝ)^2*d^2 ≤ 4*d := by
  have hp := hd.1
  rw [abs_of_nonpos (log_nonpos hp.le hd.2)] at hs
  have hh := log_le_sub_one_of_pos (show 0 < (√d)⁻¹ by positivity)
  rw [log_inv,log_sqrt hp.le] at hh
  have hl : (s:ℝ)*√d ≤ 2 := by
    have he : (s:ℝ) ≤ 2*(√d)⁻¹ := by linarith
    rw [← div_eq_mul_inv] at he
    exact (le_div_iff₀ (by positivity : 0 < √d)).mp he
  have hx := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,Real.sq_sqrt hp.le] at hx
  nlinarith [mul_le_mul_of_nonneg_right hx hp.le]

theorem logCountExp {d θ : ℝ} (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hk : d ≤ 1/4) {s : ℕ} (hs : (s:ℝ) ≤ |log d|) :
    exp ((s:ℝ)^2*d^2) ≤ 1+8*d^θ := by
  have he : d ≤ d^θ := by simpa using Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hq.2
  have hl := logCountScale hd hs
  set x := (s:ℝ)^2*d^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 1 := by linarith
  have ha := Real.abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by rwa [abs_of_nonneg hx])
  nlinarith [(abs_le.mp ha).2]

theorem tupleFluctuation {d θ D : ℝ} (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hk : d ≤ 1/4) {s : ℕ} (hs : (s:ℝ) ≤ |log d|) (Q : Measure R3) [IsProbabilityMeasure Q]
    (hm : 1-D*d^θ ≤ ∫ z : Cloud, tupleCount d s z.1 ∂initialLaw d Q) :
    Integrable (fun z : Cloud => (tupleCount d s z.1-1)^2) (initialLaw d Q) ∧
    (∫ z : Cloud, (tupleCount d s z.1-1)^2 ∂initialLaw d Q) ≤ (8+2*D)*d^θ := by
  have hp := hd.1
  obtain ⟨hi,hu⟩ := tupleSecond hp s Q
  have hj : Integrable (fun z : Cloud => tupleCount d s z.1) (initialLaw d Q) :=
    (countObservable Q (by positivity : 0 ≤ (d^2)⁻¹) (d := d) (tupleCountNonneg d s)
      (by simpa only [countTerm,mul_one] using
        (show Summable (fun n => countTerm d s (fun _ => 1) n) from (tupleMeanUpper hp s).1))).1
  constructor
  · simp_rw [show ∀ x : ℝ, (x-1)^2 = x^2-2*x+1 by intro x; ring]
    exact (hi.sub (hj.const_mul 2)).add (integrable_const _)
  rw [mseExpand hj hi]
  linarith [logCountExp hd hq hk hs]
end P23081
