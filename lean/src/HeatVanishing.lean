import ThermalRegular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {γ ν q ε H₀ : ℝ} {b : ℝ → ℝ}

def heatRatio (γ ν q R : ℝ) := R^(γ+ν) * heatLog ν R / (R^2 * R^q)

lemma heatRatio_small (h : γ+ν < 2+q) :
    Tendsto (heatRatio γ ν q) atTop (𝓝 0) := by
  have hh := (powLog_growth (sub_pos.mpr h) (-(1-ν/2))).inv_tendsto_atTop
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hr'
  have hr := zero_lt_one.trans hr'
  change (powLog _ _ R)⁻¹ = _
  rw [heatRatio,heatLog,powLog,Real.rpow_sub hr,Real.rpow_add hr,Real.rpow_two,
    Real.rpow_neg (Real.log_nonneg hr'.le),
    mul_inv,inv_inv,inv_div]
  ring

lemma HeatAngular.bulk_diss (h : HeatAngular d b ν) (hg : -(d:ℝ) < γ)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) (hk : γ+ν < 2) :
    Tendsto (fun R => diss (d:=d) (product γ b) (heatTest (bulkShare ε R) R)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := h.two_temperature hg
  have hh := heatRatio_small (γ:=γ) (ν:=ν) (q:=0) (by linarith)
  have hv := ENNReal.tendsto_ofReal (hh.const_mul (C*ε))
  rw [mul_zero,ENNReal.ofReal_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => zero_le _)
  filter_upwards [(bulk_path he).test] with R hr
  apply (hc hr.toTwoHeat).trans
  apply le_of_eq; congr 1
  rw [heatRatio,heatLog,Real.rpow_zero,bulkShare]
  ring
end P23081.V3

