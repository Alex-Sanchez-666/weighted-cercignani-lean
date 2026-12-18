import PickDensity
open MeasureTheory Real Set Filter
namespace P23081

theorem pickBernoulli (d : ℝ) (s n : ℕ) :
    1 + s * (d^2*(n:ℝ) - s*d^2 - 1) ≤ tupleCount d s n := by
  have hb (t : ℕ) (ht : t ≤ s) : (n-s)^t ≤ n.descFactorial t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ',Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_left (by omega) _) (ih (by omega))
  have he : (n:ℝ) ≤ ((n-s:ℕ):ℝ) + s := by exact_mod_cast (show n ≤ n-s+s by omega)
  have ha := one_add_mul_le_pow (show (-2:ℝ) ≤ d^2*((n-s:ℕ):ℝ)-1 by
    linarith [show 0 ≤ d^2*((n-s:ℕ):ℝ) by positivity]) s
  rw [add_sub_cancel,mul_pow] at ha
  refine le_trans ?_ (ha.trans (mul_le_mul_of_nonneg_left
    (show ((n-s:ℕ):ℝ)^s ≤ (n.descFactorial s:ℝ) by exact_mod_cast hb s le_rfl) (by positivity)))
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg d)]

theorem pickMassLower {d : ℝ} (hd : 0 < d) (Q : Measure R3) [IsProbabilityMeasure Q] (s : ℕ) :
    1 - (s*excludedCoeff*d + (s:ℝ)^2*d^2) ≤
      ∫ z, sampleWeight d s z ∂initialLaw d Q := by
  have hi : Integrable (fun z => d^2*count z) (initialLaw d Q) :=
    (countFinite (by positivity : 0 ≤ (d^2)⁻¹) d Q).const_mul _
  have hj : Integrable (sampleWeight d s) (initialLaw d Q) := by
    simpa using (sampleWeightTransport hd Q measurable_id (Eventually.of_forall fun _ => rfl) s).1
  have hk := ((hi.sub' (integrable_const ((s:ℝ)*d^2))).sub' (integrable_const 1)).const_mul (s:ℝ)
  refine le_trans ?_ (integral_mono ((integrable_const 1).add hk) hj
    (fun z => pickBernoulli d s z.1))
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hk,integral_const_mul,
    integral_sub (hi.sub' (integrable_const _)) (integrable_const _),
    integral_sub hi (integrable_const _),integral_const_mul,initialMean Q hd]
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  nlinarith [mul_le_mul_of_nonneg_left (scaledMean hd).1 (Nat.cast_nonneg (α := ℝ) s)]
end P23081
