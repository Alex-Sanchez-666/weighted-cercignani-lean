import ColdZero
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b η : ℝ}

theorem stretch_small (hb : 0 < b) (he : 0 < η) (p : ℝ) :
    Tendsto (fun x : ℝ => x^p * exp (-b*x^η)) atTop (𝓝 0) := by
  apply Tendsto.congr' _ ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/η) b hb).comp
    (tendsto_rpow_atTop he))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [comp_apply,← Real.rpow_mul hx.le,mul_div_cancel₀ _ he.ne']

lemma stretch_limit (hb : 0 < b) (he : 0 < η) (n : ℕ) :
    Tendsto (fun x : ℝ => x^n * exp (-b*x^η)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using stretch_small hb he n

lemma stretch_bound (hb : 0 < b) (he : 0 < η) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (1+x)^n * exp (-b*x^η) ≤ C := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (((stretch_limit hb he n).eventually (gt_mem_nhds zero_lt_one)).and
      (eventually_ge_atTop (1:ℝ)))
  refine ⟨max ((1+R)^n) (2^n),lt_max_of_lt_right (by positivity),?_⟩
  intro x hx
  rcases le_total x R with h|h
  · apply le_max_of_le_left
    apply le_trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
        (Real.rpow_nonneg hx _))))
    gcongr
  apply le_max_of_le_right
  have hu := (hR x h).2
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+x ≤ 2*x) n) (Real.exp_pos _).le)
  rw [mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (hR x h).1.le

lemma cold_decay (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → t ≤ 2 → Decays (d:=d) (cool t) 0 n C := by
  obtain ⟨C,hc,hu⟩ := stretch_bound (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<2) n
  refine ⟨2^d*C,by positivity,?_⟩
  intro t ht h' x
  rw [sub_zero]
  have hi := hu ‖x‖ (norm_nonneg x)
  rw [Real.rpow_two,show -(1/2:ℝ)*‖x‖^2 = -‖x‖^2/2 by ring] at hi
  apply le_trans (mul_le_mul_of_nonneg_left (cool_upper ht x) (by positivity))
  rw [mul_left_comm]
  have hp := maxwell_pos x
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) h' _)
    ((mul_le_mul_of_nonneg_left (maxwell_upper x) (by positivity)).trans hi)
    (by positivity) (by positivity)

end P23081.V3

