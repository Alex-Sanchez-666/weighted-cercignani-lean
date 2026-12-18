import DeflectionV3
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace P23081.V3
def cost (r θ : ℝ) := ENNReal.ofReal (min 1 (r^2 * θ^2))
def law (μ : Measure ℝ) (L r : ℝ) :=
  (ENNReal.ofReal (H μ r))⁻¹ • (μ.withDensity (cost r)).map (pushed L r)
lemma cost_meas (r : ℝ) : Measurable (cost r) := by unfold cost; fun_prop
lemma push_meas (L r : ℝ) : Measurable (pushed L r) := by
  unfold pushed steps
  have h : Monotone (fun x : ℝ => (⌈x⌉₊ : ℝ)) := by
    intro x y hxy
    exact Nat.cast_le.mpr (Nat.ceil_mono hxy)
  exact (h.measurable.comp (measurable_const.div (measurable_const.mul measurable_id))).mul measurable_id

variable {μ : Measure ℝ} {L r : ℝ}
lemma law_mass (hi : Integrable (fun θ : ℝ => θ^2) μ)
    (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ) (hr : 0 < r) (L : ℝ) :
    IsProbabilityMeasure (law μ L r) := by
  constructor
  have hh := (positive_cost hi hm hr).1
  unfold law
  rw [Measure.smul_apply,Measure.map_apply (push_meas L r) MeasurableSet.univ,
      preimage_univ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  have he : ∫⁻ θ, cost r θ ∂μ = ENNReal.ofReal (H μ r) := by
    exact (ofReal_integral_eq_lintegral_ofReal (intH hi r)
      (Eventually.of_forall fun θ => by change 0 ≤ min (1:ℝ) (r^2*θ^2); positivity)).symm
  rw [he,smul_eq_mul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top]

lemma law_support (hs : ∀ᵐ θ ∂μ, θ ∈ Ioc 0 (π/2)) (hL : 1 ≤ L) (hr : 4*L ≤ r) :
    ∀ᵐ θ ∂law μ L r, θ ∈ Icc (L/r) (π/2) := by
  unfold law
  apply Measure.ae_smul_measure
  apply ae_map_iff (push_meas L r).aemeasurable measurableSet_Icc |>.mpr
  apply (withDensity_absolutelyContinuous μ (cost r)).ae_le
  filter_upwards [hs] with θ hθ
  exact (steps_geometry hL hr hθ).2.1

-- For the spherical average of squared increments, the n-step estimate
-- is needed only on the original support. No regularity of β is assumed.
theorem transfer (hs : ∀ᵐ θ ∂μ, θ ∈ Ioc 0 (π/2)) (hL : 1 ≤ L) (hr : 4*L ≤ r)
    (F : ℝ → ℝ≥0∞) (hf : Measurable F)
    (ht : ∀ θ ∈ Ioc (0:ℝ) (π/2), ∀ n : ℕ, 1 ≤ n →
      F (n*θ) ≤ ENNReal.ofReal ((n:ℝ)^2) * F θ) :
    ENNReal.ofReal (H μ r) * (∫⁻ θ, F θ ∂law μ L r) ≤
      ENNReal.ofReal (4*L^2) * ∫⁻ θ, F θ ∂μ := by
  unfold law
  rw [lintegral_smul_measure,smul_eq_mul,← mul_assoc,lintegral_map hf (push_meas L r),
    lintegral_withDensity_eq_lintegral_mul _ (cost_meas r) (show Measurable (fun a => F (pushed L r a)) from hf.comp (push_meas L r)),
    ← lintegral_const_mul _ hf]
  apply le_trans (mul_le_mul_of_nonneg_right (ENNReal.mul_inv_le_one _) (zero_le _))
  rw [one_mul]
  apply lintegral_mono_ae
  filter_upwards [hs] with θ hθ
  obtain ⟨hn,_,hb⟩ := steps_geometry hL hr hθ
  simp only [Pi.mul_apply]
  apply le_trans (mul_le_mul_of_nonneg_left (ht θ hθ _ hn) (zero_le (cost r θ)))
  unfold cost
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hb) (zero_le _)
end P23081.V3
