import ClearPartners
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ G a r x y C : ℝ} {v w : Vel d} {f : Vel d → ℝ}

lemma kinetic_compare (hγ : |γ| ≤ G) (hx : 0 < x) (hy : 0 < y) (hc : 1 ≤ C)
    (h₁ : x ≤ C*y) (h₂ : y ≤ C*x) : x^γ ≤ C^G * y^γ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hc hγ) (Real.rpow_nonneg hy.le _))
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hy γ),← Real.div_rpow hx.le hy.le]
  rcases le_total 0 γ with h|h
  · rw [abs_of_nonneg h]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hy).mpr h₁) h
  · rw [abs_of_nonpos h,show x/y = (y/x)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hx).mpr h₂) (neg_nonneg.mpr h)

def thermalFactor (d : ℕ) (r : ℝ) := 1 + bath d + (1+bath d)/r

lemma thermalFactor_one (hd : 2 ≤ d) (hr : 0 < r) : 1 ≤ thermalFactor d r := by
  have h : 0 ≤ bath d := zero_le_one.trans (bath_ge hd)
  unfold thermalFactor
  linarith [show 0 ≤ (1+bath d)/r by positivity]

lemma partner_speed (hd : 2 ≤ d) (hr : 0 < r) (hγ : |γ| ≤ G)
    (h : w ∈ partner f v a r) :
    (max 1 ‖v‖)^γ ≤ (thermalFactor d r)^G * ‖v-w‖^γ := by
  have hh : 0 ≤ bath d := zero_le_one.trans (bath_ge hd)
  have hx := hr.trans_le h.2.2
  have he : 1+bath d ≤ (1+bath d)/r * ‖v-w‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left h.2.2 (by positivity)
  apply kinetic_compare hγ (by positivity) hx (thermalFactor_one hd hr)
  · apply max_le <;> unfold thermalFactor <;> rw [add_mul] <;>
      nlinarith [norm_le_norm_sub_add v w,h.1]
  apply le_trans (norm_sub_le _ _)
  have ht := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) ‖v‖) hh
  have hu := mul_nonneg (show 0 ≤ (1+bath d)/r by positivity)
    (show 0 ≤ max 1 ‖v‖ by positivity)
  unfold thermalFactor
  nlinarith [h.1,le_max_right (1:ℝ) ‖v‖]

lemma partner_lower (hd : 2 ≤ d) (hr : 0 < r) (hγ : |γ| ≤ G)
    (h : w ∈ partner f v a r) :
    ((thermalFactor d r)^G)⁻¹ * (max 1 ‖v‖)^γ ≤ ‖v-w‖^γ := by
  rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (thermalFactor_one hd hr)) G)]
  exact partner_speed hd hr hγ h

end P23081.V3

