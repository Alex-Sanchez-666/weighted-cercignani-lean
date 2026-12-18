import TwoTemperatures
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {a R t r θ : ℝ} {p p' : Phase d}

lemma heat_one (R : ℝ) (p : Phase d) : 1 ≤ heatSize R p :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

lemma TwoHeat.ratio (h : TwoHeat a R t) (hf : Flight p p' r θ) :
    log (tensor2 (twoMix a R t) (twoMix a R t) p / tensor2 (twoMix a R t) (twoMix a R t) p') ≤
      2 * heatConstant d * log R + heatSize R p / 2 := by
  have hh := congrArg (fun x : ℝ => R⁻¹^2*x) hf.conserved
  have hi := mul_le_of_le_one_left (sq_nonneg ‖p.2‖)
    (pow_le_one₀ (inv_pos.mpr h.warm).le (inv_le_one_of_one_le₀ h.radius) (n:=2))
  rw [pair_log h.pos h.pos,heatSize]
  rw [mul_pow]
  have ha := h.log_compare p.1 p'.1
  have hb := h.log_compare p.2 p'.2
  rw [mul_pow] at ha hb
  linarith only [ha,hb,hh,hi]

lemma TwoHeat.exchange (h : TwoHeat a R t) (hf : Flight p p' r θ) :
    log (tensor2 (cool R⁻¹) (cool t) p / tensor2 (cool R⁻¹) (cool t) p') ≤
      (4*(1+‖p.2‖)) * (r*θ+(r*θ)^2) := by
  have hr := inv_pos.mpr h.warm
  have ht := h.positive
  have hd : 0 ≤ t^2-R⁻¹^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hr.le ((inv_le_one_of_one_le₀ h.radius).trans h.cold.1) _)
  have hu : t^2-R⁻¹^2 ≤ 4 := by nlinarith [h.cold.2,sq_nonneg R⁻¹]
  have hz := mul_pos hf.pos hf.ang.1
  have hc := jump_square hf.right
  rw [pair_log (cool_pos hr) (cool_pos ht),Real.log_div (cool_pos hr _).ne' (cool_pos hr _).ne',
    Real.log_div (cool_pos ht _).ne' (cool_pos ht _).ne',cool_log hr,cool_log hr,cool_log ht,cool_log ht]
  linarith only [congrArg (fun x : ℝ => R⁻¹^2*x) hf.conserved,
    mul_le_mul_of_nonneg_left hc hd,
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (1+‖p.2‖)*(r*θ+(r*θ)^2))]
end P23081.V3

