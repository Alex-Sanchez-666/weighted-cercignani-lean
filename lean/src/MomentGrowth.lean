import ChargeTransfer
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a η x r t c : ℝ}

theorem exponential_power (ha : 0 < a) (hη : 0 < η) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → x^n ≤ C * exp (a*x^η) := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((n:ℝ)/η)
  refine ⟨(k.factorial:ℝ)/a^k,by positivity,?_⟩
  intro x hx
  have hx' : 0 < x := by linarith
  have hh : (n:ℝ) ≤ η*k := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hk
  have hi := Real.rpow_le_rpow_of_exponent_le hx hh
  rw [Real.rpow_natCast,Real.rpow_mul hx'.le,Real.rpow_natCast] at hi
  refine hi.trans ?_
  have hu := (div_le_iff₀ (show (0:ℝ)< k.factorial by positivity)).mp
    (pow_div_factorial_le_exp (a*x^η) (by positivity) k)
  rw [mul_pow] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem moment_high (ha : 0 < a) (hη : 0 < η) (hc : 0 < c) (hc' : c ≤ a/64) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x → 0 ≤ t → t ≤ 16*x^η →
    surcharge c t * (16*x)^n ≤ C * exp (a*x^η) := by

  obtain ⟨A,hA,h⟩ := exponential_power (by positivity : 0 < a/2) hη n
  refine ⟨c⁻¹*exp 1*(16^n*A),by positivity,?_⟩
  intro x t hx ht hu
  have hx' : 0 < x := by linarith
  have he : t ≤ c⁻¹ * exp (c*t) := by
    rw [← div_eq_inv_mul,le_div_iff₀ hc]; linarith [add_one_le_exp (c*t)]
  have he' : surcharge c t ≤ c⁻¹*exp 1*exp (a/2*x^η) := by
    refine (mul_le_mul_of_nonneg_right he (exp_pos (1+c*t)).le).trans ?_
    rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hc' ht,mul_le_mul_of_nonneg_left hu ha.le]
  rw [mul_pow]
  refine (mul_le_mul he' (mul_le_mul_of_nonneg_left (h x hx) (by positivity : 0 ≤ (16:ℝ)^n))
    (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc (16^n) A,mul_mul_mul_comm,← exp_add,show a/2*x^η + a/2*x^η = a*x^η by ring]

theorem moment_scale (hη : 0 < η) (hu : η ≤ 2) (hr : 0 ≤ r) (hx : r/4 ≤ x) :
    r^η ≤ 16*x^η := by
  have ht : 0 ≤ x := by linarith
  refine (Real.rpow_le_rpow hr (by linarith : r ≤ 4*x) hη.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) ht]
  have hi := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hu
  rw [Real.rpow_two] at hi
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def costSlope (a : ℝ) := min (1/2048) (a/64)
theorem costSlope_pos (ha : 0 < a) : 0 < costSlope a := lt_min (by norm_num) (by positivity)

end P23081.V3

