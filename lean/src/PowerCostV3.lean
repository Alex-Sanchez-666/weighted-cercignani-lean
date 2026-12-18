import AngleLawV3
open MeasureTheory Real Filter Topology
noncomputable section
namespace P23081.V3

theorem shiftPower (γ : ℝ) :
    Comparable (fun r => (1+r)^γ) (power γ) := by
  constructor
  · refine ⟨2^|γ|, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have hp : 0 < r := by linarith
    rw [power, ← div_le_iff₀ (Real.rpow_pos_of_pos hp _), ← Real.div_rpow (by positivity) hp.le]
    apply le_trans (Real.rpow_le_rpow_of_exponent_le ((one_le_div hp).mpr (by linarith)) (le_abs_self _))
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp).mpr (by linarith)) (abs_nonneg _)
  · refine ⟨2^|γ|,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have hp : 0 < r := by linarith
    rw [power, ← div_le_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < 1+r) _),
      ← Real.div_rpow hp.le (by positivity),show r/(1+r) = ((1+r)/r)⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
    apply le_trans (Real.rpow_le_rpow_of_exponent_le ((one_le_div hp).mpr (by linarith)) (neg_le_abs _))
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp).mpr (by linarith)) (abs_nonneg _)

theorem shiftJ {μ : Measure ℝ} (hi : Integrable (fun θ : ℝ => θ^2) μ) :
    Comparable (fun r => J μ (1+r)) (J μ) := by
  have mono {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : J μ a ≤ J μ b := by
    apply integral_mono (intJ hi _) (intJ hi _)
    intro θ
    exact log_le_log (by positivity : 0 < 1 + a^2 * θ^2)
      (add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb 2) (sq_nonneg θ)) _)
  constructor
  · refine ⟨2^2,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact (mono (by linarith : 0 ≤ 1+r) (by linarith : 1+r ≤ 2*r)).trans
      (angular_scale hi r 2 (by norm_num)).2
  · refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [one_mul]
    exact mono (by linarith) (by linarith)

theorem Below.times {a b c d : ℝ → ℝ} (h : Below a b) (k : Below c d)
    (hc : ∀ᶠ r in atTop, 0 ≤ c r) (hb : ∀ᶠ r in atTop, 0 ≤ b r) :
    Below (fun r => a r * c r / r^2) (fun r => b r * d r / r^2) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,k⟩ := k
  refine ⟨x*y,mul_pos hx hy,?_⟩
  filter_upwards [h,k,hc,hb] with r hu hv hw ht
  have H := div_le_div_of_nonneg_right (mul_le_mul hu hv hw (mul_nonneg hx.le ht)) (sq_nonneg r)
  exact H.trans_eq (by ring)

theorem finite_cost {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hi : Integrable (fun θ : ℝ => θ^2) μ) (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ) (γ : ℝ) :
    Comparable (fun r => K μ γ r / r^2) (fun r => r^γ * log r / r^2) := by
  have h := shiftJ hi
  have k := finite_log hi hm
  constructor
  · apply (shiftPower γ).1.times (h.1.trans k.1)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact (positive_cost hi hm (by positivity : 0 < 1+r)).2.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact Real.rpow_nonneg hr.le γ
  · apply (shiftPower γ).2.times (k.2.trans h.2)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr using log_nonneg hr
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact Real.rpow_nonneg (by positivity) γ

theorem finite_sublevel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hi : Integrable (fun θ : ℝ => θ^2) μ) (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ) (γ q : ℝ) :
    exactTest (fun r => K μ γ r / r^2) (power q) ↔ 2 ≤ γ ∧ q ≤ γ-2 := by
  have e : Comparable (fun r => r^γ * log r / r^2)
      (fun r => r^(γ-2) * (log r)^(1:ℝ)) := by
    constructor <;> refine ⟨1,one_pos,?_⟩ <;>
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr <;>
      rw [one_mul,Real.rpow_one,Real.rpow_sub hr,Real.rpow_two] <;> exact le_of_eq (by ring)
  have h := finite_cost hi hm γ
  have k := log_scale_power (γ-2) 1 zero_le_one
  unfold exactTest
  rw [h.test,h.test,e.test,e.test,k.test,k.test,sub_nonneg]
theorem inverse_power_gain (s η : ℝ) (hs : 2 < s) :
    let γ := (s-5)/(s-1)
    let ν := 2/(s-1)
    γ+ν < 1 ∧ γ+ν-2+(1-ν/2)*η = ((s-2)*η-(s+1))/(s-1) ∧
    (0 ≤ γ+ν-2+(1-ν/2)*η ↔ (s+1)/(s-2) ≤ η) ∧
    ((s+1)/(s-2) ≤ 2 ↔ 5 ≤ s) := by
  dsimp
  have h1 : 0 < s-1 := by linarith
  have h2 : 0 < s-2 := by linarith
  have h : (s-5)/(s-1)+2/(s-1)-2+(1-2/(s-1)/2)*η =
      ((s-2)*η-(s+1))/(s-1) := by field_simp; ring
  refine ⟨?_,h,?_,?_⟩
  · rw [← add_div,div_lt_iff₀ h1]; linarith
  · rw [h,le_div_iff₀ h1,div_le_iff₀ h2]; constructor <;> intro ht <;> nlinarith
  · rw [div_le_iff₀ h2]; constructor <;> intro ht <;> linarith

theorem window_exponent (ν η p : ℝ) (hn : ν ≤ 2) :
    max η (η+ν*(1-η/2) + min 0 ((1-η/2-p)*(2-ν))) =
      2 - min (2-η) ((2-ν)*max (1-η/2) p) := by
    have e (a b : ℝ) : 2 - min a b = max (2-a) (2-b) := by
      rcases le_total a b with h|h
      · rw [min_eq_left h,max_eq_left (by linarith)]
      · rw [min_eq_right h,max_eq_right (by linarith)]
    rw [e]
    congr 1
    · ring
    rcases le_total p (1-η/2) with h|h
    · rw [max_eq_left h,min_eq_left (mul_nonneg (by linarith) (by linarith))]
      ring
    · rw [max_eq_right h,min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      ring

end P23081.V3
