import HeatAngular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {ν R r : ℝ} {b : ℝ → ℝ}

lemma heat_scale (d : ℕ) (b : ℝ → ℝ) (hl : 0 < log R) (r : ℝ) :
    (∫ θ, heatCost R r θ ∂beta d b) = log R * H (beta d b) (r / √(log R)) := by
  rw [H,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  rw [heatCost,mul_min_of_nonneg _ _ hl.le,mul_one,div_pow,Real.sq_sqrt hl.le]
  congr 1
  field_simp

lemma heat_power (hr : 0 < r) (hl : 0 < log R) (ν : ℝ) :
    log R * (r / √(log R))^ν = r^ν * (log R)^(1-ν/2) := by
  rw [Real.div_rpow hr.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul hl.le,
    show (1:ℝ)/2 * ν = ν/2 by ring,Real.rpow_sub hl,Real.rpow_one]
  ring

def heatLog (ν R : ℝ) := (log R)^(1-ν/2)

lemma HeatAngular.bound (h : HeatAngular d b ν) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < log R → ∀ r, 0 ≤ r →
      rawQ d (fun _ => b) (heatCost R) γ r ≤ C * heatLog ν R * r^(γ+ν) := by
  obtain ⟨C,hC,hc⟩ := h.uniform_count
  refine ⟨C,hC,?_⟩
  intro R hR r hr
  rcases hr.eq_or_lt with hz|hp
  · subst r
    have he : heatCost R 0 = fun _ => 0 := by
      ext θ; simp [heatCost,min_eq_right hR.le]
    rw [rawQ,he,integral_zero,mul_zero,heatLog]
    positivity
  rw [rawQ,heat_scale d b hR r]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hc _ (div_pos hp (Real.sqrt_pos.mpr hR))) hR.le) (by positivity))
  rw [mul_left_comm (log R),heat_power hp hR,heatLog,Real.rpow_add hp]
  exact le_of_eq (by ring)
end P23081.V3

