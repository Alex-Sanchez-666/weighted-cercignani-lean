import HeatShape
import HeatGaussian
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def cloudConst (d : ℕ) := (128*heatConstant d)*2^d*4

lemma cloud_pos (d : ℕ) : 0 < cloudConst d := by
  have hh : 0 < heatConstant d := by linarith [heat_const d]
  unfold cloudConst; positivity

variable {R a t : ℝ}

lemma TwoHeat.envelope (h : TwoHeat a R t) (p : Phase d) :
    heatPay R t p ≤ cloudConst d * ((R⁻¹)^d *
      (exp (-(1/12)*‖R⁻¹ • (p.1-p.2)‖^2)*exp (-(1/12)*‖p.2‖^2))) := by
  have hh : 0 < heatConstant d := by linarith [heat_const d]
  have hp := h.warm
  have hs := zero_lt_one.trans_le (heat_one R p)
  have he := heat_exp (by positivity) (heat_distance h.radius p)
  apply le_trans (mul_le_mul_of_nonneg_left (h.densities p)
    (by positivity : 0 ≤ 128*heatConstant d*heatSize R p))
  have hg := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 128*heatConstant d*((R⁻¹)^d*2^d))
  unfold heatSize cloudConst
  linarith only [hg]

lemma heat_power_eq (hr : 0 < R) (κ : ℝ) (p : Phase d) :
    (P23081.V3.radius p)^κ = R^κ * ‖R⁻¹ • (p.1-p.2)‖^κ := by
  rw [← Real.mul_rpow hr.le (norm_nonneg _),norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,radius]

lemma TwoHeat.cloud (h : TwoHeat a R t) (κ : ℝ) (p : Phase d) :
    (P23081.V3.radius p)^κ * heatPay R t p ≤ cloudConst d * R^κ * heatCloud κ R p := by
  rw [heat_power_eq h.warm]
  apply le_trans (mul_le_mul_of_nonneg_left (h.envelope p)
    (mul_nonneg (Real.rpow_nonneg h.warm.le _) (Real.rpow_nonneg (norm_nonneg _) _)))
  unfold heatCloud heatKernel
  exact le_of_eq (by ring)

lemma TwoHeat.pay_nn (h : TwoHeat a R t) (p : Phase d) : 0 ≤ heatPay R t p := by
  have hh : 0 < heatConstant d := by linarith [heat_const d]
  have hs := zero_lt_one.trans_le (heat_one R p)
  exact mul_nonneg (by positivity) (mul_pos (cool_pos (inv_pos.mpr h.warm) _)
    (cool_pos h.positive _)).le
end P23081.V3

