import HeatSublevel
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {a R : ℝ} {x : Vel d}

def heatFloor (d : ℕ) := exp (-(d:ℝ)/2 * log (2*π)-2)

lemma HeatTest.hot_lower (h : HeatTest a R) (hu : ‖x‖ ≤ 2*R) :
    a * ((R⁻¹)^d * heatFloor d) ≤ heatTest a R x := by
  have hr := h.warm
  have hi : R⁻¹*‖x‖ ≤ 2 := by
    rw [inv_mul_le_iff₀ hr]; linarith
  have he : heatFloor d ≤ maxwell (R⁻¹ • x) := by
    apply (Real.le_log_iff_exp_le (maxwell_pos _)).mp
    rw [log_maxwell_eq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
    linarith [pow_le_pow_left₀ (by positivity) hi 2]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (R⁻¹)^d)) h.mass.1.le)
  exact le_add_of_nonneg_left (mul_pos (sub_pos.mpr h.mass.2) (cool_pos h.positive _)).le

lemma HeatTest.shell_log (h : HeatTest a R) (hr : 4*((d:ℝ)+6) ≤ R)
    (hl : R ≤ ‖x‖) (hu : ‖x‖ ≤ 2*R) :
    1 + R^2/4 ≤ logRatio (heatTest a R) x := by
  have hp := h.warm
  have ha := h.mass.1
  have hv : 0 < heatFloor d := exp_pos _
  have hk := Real.log_le_log (by positivity) (h.hot_lower hu)
  rw [Real.log_mul ha.ne' (by positivity),Real.log_mul (by positivity) hv.ne',
    Real.log_pow,Real.log_inv,heatFloor,Real.log_exp] at hk
  rw [logRatio,Real.log_div (show 0 < heatTest a R x from h.pos x).ne' (maxwell_pos _).ne',log_maxwell_eq]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
    (show 0 ≤ (d:ℝ)+4 by positivity)
  linarith only [hk,hh,mul_le_mul_of_nonneg_right hr hp.le,h.log_mass,
    pow_le_pow_left₀ hp.le hl 2,Nat.cast_nonneg (α:=ℝ) d,hp]
end P23081.V3

