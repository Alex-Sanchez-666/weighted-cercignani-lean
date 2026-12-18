import PacketOperations
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def massFee (d : ℕ) (U : ℝ) := U + (d:ℝ)/2 * log (2*π) + 1

lemma massFee_ge (d : ℕ) {U : ℝ} (hu : 0 ≤ U) : 1 ≤ massFee d U := by
  have he : |sin (π/2)| ≤ |π/2| := Real.abs_sin_le_abs
  rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at he
  have hh := log_nonneg (show 1 ≤ 2*π by linarith)
  unfold massFee; exact le_add_of_nonneg_left (by positivity)

lemma split_phi {a b m k l : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 < m)
    (hk : log (a/m) ≤ k) (hl : log ((a+b)/m) ≤ l) :
    m * phi ((a+b)/m) ≤ k*a + l*b + m - a := by
  have hx := add_pos_of_pos_of_nonneg ha hb
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx ha)) ha.le
  rw [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at hh
  have he : log ((a+b)/m) = log (a/m) + log ((a+b)/a) := by
    rw [log_div hx.ne' hm.ne',log_div ha.ne' hm.ne',log_div hx.ne' ha.ne']; ring
  rw [phi,mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ hm.ne']
  have hr := mul_le_mul_of_nonneg_left (he.le.trans (add_le_add hk le_rfl)) ha.le
  linarith only [hh,hr,mul_le_mul_of_nonneg_left hl hb]

lemma cool_entropy_density {x : Vel d} {t c b U : ℝ} (ht : 1 ≤ t) (hc : 0 < c) (hc' : c ≤ 1)
    (hb : 0 ≤ b) (hu : c * cool t x + b ≤ U) :
    maxwell x * phi ((c*cool t x + b)/maxwell x) ≤
      (d * log t) * (c*cool t x) + (massFee d U-1)*b + ‖x‖^2 * b + maxwell x - c*cool t x := by
  have hp := zero_lt_one.trans_le ht
  have ha := mul_pos hc (cool_pos hp x)
  have hm := maxwell_pos x
  have hk : log (c*cool t x / maxwell x) ≤ d * log t := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    rw [div_le_iff₀ hm]
    exact (mul_le_of_le_one_left (cool_pos hp x).le hc').trans (cool_upper ht x)
  have hl : log ((c*cool t x+b)/maxwell x) ≤ massFee d U-1 + ‖x‖^2 := by
    rw [log_div (by positivity) hm.ne',log_maxwell_eq,massFee]
    nlinarith [log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg ha hb)]
  refine (split_phi ha hb hm hk hl).trans ?_
  exact le_of_eq (by ring)

end P23081.V3

