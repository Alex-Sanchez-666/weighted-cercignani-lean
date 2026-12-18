import BeltLevels
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def smallDyadic (j : ℕ) : ℝ := (1/4) * (1/2:ℝ)^j

lemma dyadic_small (j : ℕ) : SmallAngle (smallDyadic j) := by
  unfold smallDyadic
  exact ⟨by positivity, mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))⟩

lemma dyadic_level (K : ℝ) (N j : ℕ) :
    K / smallDyadic j ^ N = K * 4^N * ((2:ℝ)^N)^j := by
  rw [smallDyadic,mul_pow,div_pow,div_pow,div_pow,one_pow,one_pow,one_pow,
    ← pow_mul,← pow_mul,Nat.mul_comm j N]
  field_simp

lemma dyadic_cover {A B x : ℝ} (ha : 1 < A) (hb : 1 < B) (hx : A * B < x) :
    ∃ m : ℕ, (∀ j < m, A * B^j < x) ∧ log x ≤ log (A * B^2) * m := by
  have hp := zero_lt_one.trans ha
  have hq := zero_lt_one.trans hb
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    ((one_le_div (mul_pos hp hq)).mpr hx.le) hb
  refine ⟨n+1,fun j hj => ?_,?_⟩
  · rw [le_div_iff₀ (mul_pos hp hq)] at hn
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le (Nat.le_of_lt_succ hj)) hp.le
    refine h₁.trans_lt ?_
    nlinarith [mul_pos (mul_pos hp (pow_pos hq n)) (sub_pos.mpr hb)]
  · rw [div_lt_iff₀ (mul_pos hp hq)] at hn'
    have hh := Real.log_le_log (by linarith [mul_pos hp hq] : 0 < x) hn'.le
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul hp.ne' hq.ne'] at hh
    rw [Real.log_mul hp.ne' (by positivity),Real.log_pow]
    push_cast at *
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.log_pos ha).le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.log_pos hb).le]

lemma dyadic_rate {ν ν₀ : ℝ} (hp : 0 < ν₀) (hn : ν₀ ≤ ν) (j : ℕ) :
    ENNReal.ofReal (smallDyadic j ^ ν) ≤ ENNReal.ofReal ((1/2:ℝ)^ν₀)^j := by
  have ht : 0 < smallDyadic j := (dyadic_small j).1
  rw [← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh : smallDyadic j ≤ (1/2:ℝ)^j :=
    mul_le_of_le_one_left (by positivity) (by norm_num)
  refine (Real.rpow_le_rpow_of_exponent_ge ht (by linarith [(dyadic_small j).2]) hn).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow ht.le hh hp.le

end P23081.V3

