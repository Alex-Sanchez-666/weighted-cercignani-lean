import ShellLower
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma phi_strict {x : ℝ} (hx : 1 < x) : 0 < phi x := by
  have hp := zero_lt_one.trans hx
  have hh := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) (show x⁻¹ ≠ 1 by simpa using hx.ne')
  rw [log_inv] at hh
  have he := mul_lt_mul_of_pos_left hh hp
  rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at he
  unfold phi; linarith

lemma phi_rise {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) : phi x ≤ phi y := by
  have hp := zero_lt_one.trans_le hx
  have hq := hp.trans_le hy
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hq.le
  rw [log_div hp.ne' hq.ne',mul_sub _ (x/y),mul_div_cancel₀ _ hq.ne',mul_one] at hh
  unfold phi
  nlinarith [mul_le_mul_of_nonneg_right hy (log_nonneg hx)]

lemma cool_dominates [NeZero d] {t : ℝ} (ht : 1 < t) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x : Vel d, ‖x‖ ≤ r → maxwell x < c * cool t x := by
  have hp : 1 < t^d := one_lt_pow₀ ht (NeZero.ne d)
  obtain ⟨c,hc,hc'⟩ := exists_between (inv_lt_one_of_one_lt₀ hp)
  have he : 0 < c := lt_trans (by positivity : 0 < (t^d)⁻¹) hc
  have hx : maxwell (0 : Vel d) < c * cool t (0 : Vel d) := by
    rw [cool,smul_zero,← mul_assoc]
    have hh : 1 < c * t^d := by
      rw [← one_div] at hc
      exact (div_lt_iff₀ (by linarith)).mp hc
    exact lt_mul_of_one_lt_left (maxwell_pos _) hh
  have hu := isOpen_lt (maxwell_cont (d:=d)) (show Continuous (fun x : Vel d => c * cool t x) by fun_prop)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  exact ⟨c,he,hc',r/2,by positivity,fun x hx => hs (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))⟩

end P23081.V3

