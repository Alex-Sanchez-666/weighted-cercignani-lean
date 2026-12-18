import GasV3
open MeasureTheory Real Filter Topology
noncomputable section
namespace P23081.V3
variable {μ : Measure ℝ} (hi : Integrable (fun θ : ℝ => θ^2) μ)

lemma lower_log (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    log (1+x) * min 1 y ≤ log (1+x*y) := by
  rcases le_total 1 y with h|h
  · rw [min_eq_left h,mul_one]
    apply log_le_log (by positivity)
    nlinarith
  rw [min_eq_right h]
  rcases hy.eq_or_lt with e|e
  · simp [← e]
  have t := log_scale (mul_nonneg hx hy) (one_le_inv₀ e |>.mpr h)
  rw [show y⁻¹ * (x*y) = x by field_simp,inv_mul_eq_div] at t
  exact (le_div_iff₀ e).mp t

include hi
theorem log_lower (r : ℝ) : log (1+r^2) * H μ 1 ≤ J μ r := by
  unfold H J
  rw [← integral_const_mul]
  apply integral_mono ((intH hi 1).const_mul _) (intJ hi r)
  intro θ
  simpa only [one_pow,one_mul] using lower_log (r^2) (θ^2) (sq_nonneg _) (sq_nonneg _)

theorem log_upper [IsFiniteMeasure μ] (r : ℝ) :
    J μ r ≤ log (1+r^2) * μ.real Set.univ + ∫ θ : ℝ, θ^2 ∂μ := by
  have h := (integrable_const (μ := μ) (log (1+r^2))).add hi
  apply le_trans (integral_mono (intJ hi r) h ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi,integral_const,smul_eq_mul,mul_comm]
  intro θ
  change log (1+r^2*θ^2) ≤ log (1+r^2) + θ^2
  calc
    _ ≤ log ((1+r^2)*(1+θ^2)) := log_le_log (by positivity) (by nlinarith [sq_nonneg θ,sq_nonneg r])
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity)]
      linarith [log_le_sub_one_of_pos (show 0 < 1+θ^2 by positivity)]

theorem finite_count [IsFiniteMeasure μ] (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ) :
    Comparable (H μ) (power 0) := by
  constructor
  · refine ⟨μ.real Set.univ + 1, by positivity, ?_⟩
    filter_upwards with r
    simp only [power,Real.rpow_zero,mul_one]
    have f := integral_mono (intH hi r) (integrable_const (μ := μ) (1:ℝ))
      (fun θ => min_le_left _ _)
    simp only [integral_const,smul_eq_mul,mul_one] at f
    exact f.trans (by linarith)
  · have hp := (positive_cost hi hm one_pos).1
    refine ⟨(H μ 1)⁻¹,inv_pos.mpr hp,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [power,Real.rpow_zero,inv_mul_eq_div,one_le_div hp]
    apply integral_mono (intH hi 1) (intH hi r)
    intro θ
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (by nlinarith : (1:ℝ)^2 ≤ r^2) (sq_nonneg θ))

theorem finite_log [IsFiniteMeasure μ] (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ) :
    Comparable (J μ) log := by
  constructor
  · refine ⟨3*μ.real Set.univ + (∫ θ : ℝ, θ^2 ∂μ),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (exp 1),eventually_ge_atTop (2:ℝ)] with r he hr
    have h := log_le_log (exp_pos 1) he
    rw [log_exp] at h
    have u : log (1+r^2) ≤ 3 * log r := by
      have hh : 1+r^2 ≤ r^3 := by nlinarith [mul_nonneg (show 0 ≤ r-2 by linarith) (sq_nonneg r)]
      simpa [log_pow] using log_le_log (by positivity) hh
    apply (log_upper hi r).trans
    rw [add_mul,mul_right_comm (3:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_right u (by positivity)) (le_mul_of_one_le_right hm.le h)
  · have hp := (positive_cost hi hm one_pos).1
    refine ⟨(H μ 1)⁻¹,inv_pos.mpr hp,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [inv_mul_eq_div,le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right (log_le_log (by linarith : 0 < r) (by nlinarith : r ≤ 1+r^2)) hp.le).trans (log_lower hi r)
theorem finite_expo_test [IsFiniteMeasure μ] (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ)
    {η : ℝ} (he : η ≤ 2) (γ q : ℝ) :
    Below (power q) (gain μ γ η) ↔ q ≤ γ+η-2 := by
  rcases he.eq_or_lt with h|h
  · subst η
    rw [(gaussian_gain hi hm γ).test, power_test]
    simp
  have hg := gain_power (γ := γ) h (finite_count hi hm)
  rw [hg.test,power_test]
  ring_nf

theorem hard_sphere_test [IsFiniteMeasure μ] (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ)
    {η : ℝ} (he : η ≤ 2) : Below (power 0) (gain μ 1 η) ↔ 1 ≤ η := by
  rw [finite_expo_test hi hm he]
  constructor <;> intro h <;> linarith
end P23081.V3
