import ReviewUniform
open MeasureTheory Real Filter Topology
noncomputable section
namespace P23081.V3
-- μ is the polar angular measure β(θ)dθ, extended by zero.
def H (μ : Measure ℝ) (s : ℝ) := ∫ θ, min 1 (s^2 * θ^2) ∂μ
def J (μ : Measure ℝ) (s : ℝ) := ∫ θ, log (1 + s^2 * θ^2) ∂μ
def A (μ : Measure ℝ) (γ r : ℝ) := (1+r)^γ * H μ (1+r)
def K (μ : Measure ℝ) (γ r : ℝ) := (1+r)^γ * J μ (1+r)
def gain (μ : Measure ℝ) (γ η r : ℝ) := r^(γ+η-2) * H μ (r^(1-η/2))

variable {μ : Measure ℝ} (hi : Integrable (fun θ : ℝ => θ^2) μ)
include hi
theorem intH (s : ℝ) : Integrable (fun θ : ℝ => min 1 (s^2 * θ^2)) μ := by
  refine (hi.const_mul (s^2)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop (disch := intros; positivity)) ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact min_le_right _ _

theorem intJ (s : ℝ) : Integrable (fun θ : ℝ => log (1+s^2 * θ^2)) μ := by
  refine (hi.const_mul (s^2)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop (disch := intros; positivity)) ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by simp; positivity))]
  linarith [log_le_sub_one_of_pos (show 0 < 1+s^2 * θ^2 by positivity)]

theorem angular_bounds (s : ℝ) :
    H μ s ≤ 2 * J μ s ∧ J μ s ≤ s^2 * ∫ θ : ℝ, θ^2 ∂μ := by
  unfold H J
  constructor
  · rw [← integral_const_mul]
    apply integral_mono (intH hi s) ((intJ hi s).const_mul 2)
    intro θ
    change min 1 (s^2*θ^2) ≤ 2 * log (1+s^2*θ^2)
    set x := s^2*θ^2
    have hx : 0 ≤ x := by positivity
    have hp : 0 < 1+x := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) (by norm_num : (0:ℝ) ≤ 2))
    rw [show (1:ℝ) - (1+x)⁻¹ = x/(1+x) by field_simp; ring]
    rw [← mul_div_assoc, le_div_iff₀ hp]
    rcases le_total 1 x with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; nlinarith
  · rw [← integral_const_mul]
    apply integral_mono (intJ hi s) (hi.const_mul (s^2))
    intro θ
    change log (1+s^2 * θ^2) ≤ s^2 * θ^2
    linarith [log_le_sub_one_of_pos (show 0 < 1+s^2 * θ^2 by positivity)]

omit hi in
theorem truncate_kick (γ η r : ℝ) (hr : 0 < r) :
    r^2 * gain μ γ η r = r^γ * ∫ θ : ℝ, min ((r*θ)^2) (r^η) ∂μ := by
  have he : (r^(1-η/2))^2 = r^2 / r^η := by
    rw [← Real.rpow_two (r^(1-η/2)), ← Real.rpow_mul hr.le, show (1-η/2)*2 = 2-η by ring, Real.rpow_sub hr, Real.rpow_two]
  have hfun : (fun θ : ℝ => min ((r*θ)^2) (r^η)) =
      fun θ => r^η * min 1 ((r^(1-η/2))^2 * θ^2) := by
    funext θ
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one, min_comm, he, mul_pow]
    congr 1
    field_simp
  unfold gain H
  rw [hfun, integral_const_mul, Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_two]
  field_simp
omit hi in
lemma log_scale {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) :
    log (1 + a*x) ≤ a * log (1+x) := by
  have hp : 0 < 1+x := by positivity
  have hq : 0 < 1+a*x := by positivity
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at h
  have e : (1+a*x)/(1+x)-1 = (a-1)*(1-(1+x)⁻¹) := by field_simp; ring
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) (sub_nonneg.mpr ha)]

theorem angular_scale (s t : ℝ) (ht : 1 ≤ t) :
    H μ (t*s) ≤ t^2 * H μ s ∧ J μ (t*s) ≤ t^2 * J μ s := by
  have h : 1 ≤ t^2 := by nlinarith
  unfold H J
  constructor
  · rw [← integral_const_mul]
    apply integral_mono (intH hi _) ((intH hi s).const_mul _)
    intro θ
    change min 1 ((t*s)^2 * θ^2) ≤ t^2 * min 1 (s^2 * θ^2)
    rw [mul_pow, mul_assoc, mul_min_of_nonneg _ _ (sq_nonneg _), mul_one]
    exact min_le_min h le_rfl
  · rw [← integral_const_mul]
    apply integral_mono (intJ hi _) ((intJ hi s).const_mul _)
    intro θ
    change log (1+(t*s)^2*θ^2) ≤ t^2 * log (1+s^2*θ^2)
    rw [mul_pow, mul_assoc]
    exact log_scale (by positivity) h

theorem positive_cost (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ) {s : ℝ} (hs : 0 < s) :
    0 < H μ s ∧ 0 < J μ s := by
  have h : 0 < H μ s := by
    apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun θ => by
      change 0 ≤ min (1:ℝ) (s^2 * θ^2); positivity) (intH hi s)).mpr
    have h0 := (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun θ => sq_nonneg θ) hi).mp hm
    apply lt_of_lt_of_le h0 (measure_mono ?_)
    intro θ hn
    simp only [Function.mem_support] at *
    exact (lt_min zero_lt_one (mul_pos (by positivity) (lt_of_le_of_ne (sq_nonneg θ) (Ne.symm hn)))).ne'
  exact ⟨h, by linarith [(angular_bounds hi s).1]⟩
end P23081.V3
