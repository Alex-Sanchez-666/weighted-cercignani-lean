import MixtureV3
open Real MeasureTheory Filter
noncomputable section
namespace P23081.V3
def budget (p b : ℝ) := b * phi (p/b) + |p-b|
lemma budget_pos {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) : 0 ≤ budget p b :=
  add_nonneg (mul_nonneg hb.le (phi_nonneg (div_nonneg hp hb.le))) (abs_nonneg _)

lemma positive_log {p b : ℝ} (hb : 0 < b) :
    p*log (p/b) ≤ budget p b := by
  unfold budget phi
  rw [mul_add,mul_sub,← mul_assoc, mul_div_cancel₀ _ hb.ne',mul_one]
  linarith [le_abs_self (p-b)]

lemma sample_point {u p b a : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) (hb : 0 < b)
    (ha : 0 < a) (h : u ≤ a*p) :
    u * log (u/b) ≤ u * log a + a * budget p b := by
  rcases hu.eq_or_lt with e|e
  · simpa [← e] using mul_nonneg ha.le (budget_pos hp hb)
  have hpp : 0 < p := pos_of_mul_pos_right (e.trans_le h) ha.le
  have k := log_le_log (div_pos e hb) (div_le_div_of_nonneg_right h hb.le)
  rw [mul_div_assoc,log_mul ha.ne' (div_pos hpp hb).ne'] at k
  apply le_trans (mul_le_mul_of_nonneg_left k hu)
  rw [mul_add]
  apply add_le_add le_rfl
  rcases le_total 0 (log (p/b)) with hl|hl
  · apply le_trans (mul_le_mul_of_nonneg_right h hl)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (positive_log hb) ha.le
  exact (mul_nonpos_of_nonneg_of_nonpos hu hl).trans (mul_nonneg ha.le (budget_pos hp hb))

theorem good_cloud_KL {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u p b : α → ℝ} {a : ℝ} (ha : 0 < a) (hi : Integrable u μ)
    (hm : ∫ x, u x ∂μ = 1)
    (hs : ∀ᵐ x ∂μ, 0 ≤ u x ∧ 0 ≤ p x ∧ 0 < b x ∧ u x ≤ a * p x)
    (hb : Integrable b μ)
    (hj : Integrable (fun x => budget (p x) (b x)) μ) :
    (∫ x, u x * log (u x / b x) ∂μ) ≤ log a + a * ∫ x, budget (p x) (b x) ∂μ := by
    have ht : Integrable (fun x => u x * log (u x / b x)) μ := by
      apply ((hi.sub hb).norm.add ((hi.mul_const (log a)).add (hj.const_mul a)).norm).mono'
      · exact hi.aestronglyMeasurable.mul (hi.aemeasurable.div hb.aemeasurable).log.aestronglyMeasurable
      filter_upwards [hs] with x hx
      have lo : u x - b x ≤ u x * log (u x / b x) := by
        have t := mul_nonneg hx.2.2.1.le (phi_nonneg (div_nonneg hx.1 hx.2.2.1.le))
        unfold phi at t
        rw [mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ hx.2.2.1.ne',mul_one] at t
        linarith
      have up := sample_point hx.1 hx.2.1 hx.2.2.1 ha hx.2.2.2
      simp only [Pi.add_apply,Pi.sub_apply,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [neg_le_abs (u x-b x),abs_nonneg (u x*log a + a*budget (p x) (b x))],
        by linarith [abs_nonneg (u x-b x),le_abs_self (u x*log a + a*budget (p x) (b x))]⟩
    have h : (∫ x, u x * log (u x / b x) ∂μ) ≤
        ∫ x, u x * log a + a * budget (p x) (b x) ∂μ := by
      apply integral_mono_ae ht ((hi.mul_const _).add (hj.const_mul _))
      filter_upwards [hs] with x hx
      exact sample_point hx.1 hx.2.1 hx.2.2.1 ha hx.2.2.2
    rw [integral_add (hi.mul_const _) (hj.const_mul _),integral_mul_const,hm,one_mul,
      integral_const_mul] at h
    exact h

end P23081.V3
