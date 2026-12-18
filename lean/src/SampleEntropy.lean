import PreparedBridge
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def entropyGap (p b : ℝ) := p*log (p/b)-(p-b)

theorem gapNonneg {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) : 0 ≤ entropyGap p b := by
  rcases hp.eq_or_lt with he|he
  · subst p; simpa [entropyGap] using hb.le
  exact (entropySandwich he hb).1

theorem gapUpper {p b L : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hl : 1 ≤ L)
    (hc : b < p → log (p/b) ≤ L) : entropyGap p b ≤ L*|p-b| := by
  unfold entropyGap
  rcases le_or_gt p b with h|h
  · have hx := log_nonpos (div_nonneg hp hb.le) ((div_le_one hb).mpr h)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_nonpos_of_nonneg_of_nonpos hp hx,
      mul_le_mul_of_nonneg_right hl (neg_nonneg.mpr (sub_nonpos.mpr h))]
  rw [abs_of_pos (sub_pos.mpr h)]
  have hx := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hb.trans h) hb)) hb.le
  rw [mul_sub,mul_div_cancel₀ _ hb.ne'] at hx
  linarith [mul_le_mul_of_nonneg_right (hc h) (sub_nonneg.mpr h.le)]

theorem normalizeLog {p b m : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hm : 0 < m) :
    p/m*log (p/m/b) = (entropyGap p b+(p-b)-p*log m)/m := by
  rcases hp.eq_or_lt with he|he
  · subst p; simp [entropyGap]
  rw [entropyGap,log_div (div_pos he hm).ne' hb.ne',log_div he.ne' hm.ne',log_div he.ne' hb.ne']
  ring

theorem massGap {m : ℝ} (hm : 0 < m) : m-1 ≤ m*log m := by
  have h := (entropySandwich hm zero_lt_one).1
  rw [div_one] at h
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p b : X → ℝ} {m : ℝ}

theorem normalizedLogIntegral (hp : ∀ x, 0 ≤ p x) (hb : ∀ x, 0 < b x)
    (hi : Integrable p μ) (hj : Integrable b μ) (hm : 0 < m)
    (he : (∫ x, p x ∂μ) = m) (hu : (∫ x, b x ∂μ) = 1)
    (hg : Integrable (fun x => entropyGap (p x) (b x)) μ) :
    Integrable (fun x => p x/m*log (p x/m/b x)) μ ∧
    (∫ x, p x/m*log (p x/m/b x) ∂μ) ≤ (∫ x, entropyGap (p x) (b x) ∂μ)/m := by
  simp_rw [fun x => normalizeLog (hp x) (hb x) hm]
  have hs := hg.add (hi.sub hj)
  refine ⟨(hs.sub (hi.mul_const (log m))).div_const m,?_⟩
  rw [integral_div]
  have hh := integral_sub' hs (hi.mul_const (log m))
  rw [integral_add' hg (hi.sub hj),integral_sub' hi hj,integral_mul_const,he,hu] at hh
  refine div_le_div_of_nonneg_right ?_ hm.le
  simp only [Pi.sub_apply,Pi.add_apply] at hh
  rw [hh]
  linarith [massGap hm]
end P23081
