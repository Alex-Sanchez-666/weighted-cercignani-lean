import CutPrimitive
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν a u s : ℝ}

def modelCount (ν a u : ℝ) := cutInt (nearPower ν a) u
def modelSum (ν a u s : ℝ) :=
  log s * modelCount ν a u s + cutInt (fun θ => log θ * nearPower ν a θ) u s

lemma model_slope (ν a : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    HasDerivAt (modelCount ν a u) (growthRate ν a s) s := by
  have hp := zero_lt_one.trans (cutInterval hu hs).1
  convert smooth_cut (nearPower_meas ν a) (fun _ hx => nearPower_cont ν a hx) hu hs using 1
  rw [growthRate,powLog,nearPower,inv_inv,Real.inv_rpow hp.le,
    ← Real.rpow_neg hp.le,show -(-1-ν) = 1+ν by ring,Real.rpow_add hp,Real.rpow_one]
  field_simp

lemma model_log_slope (ν a : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    HasDerivAt (modelSum ν a u) (modelCount ν a u s / s) s := by
  have hp := zero_lt_one.trans (cutInterval hu hs).1
  have hi := smooth_cut (nearPower_meas ν a) (fun _ hx => nearPower_cont ν a hx) hu hs
  have hh := smooth_cut (g:=fun θ => log θ * nearPower ν a θ)
    (Real.measurable_log.mul (nearPower_meas _ _))
    (fun x hx => (continuousAt_id.log hx.1.ne').mul (nearPower_cont _ _ hx)) hu hs
  convert ((Real.hasDerivAt_log hp.ne').fun_mul hi).add hh using 1
  simp only [Real.log_inv,modelCount]
  ring

lemma model_count_limit (hν : 0 < ν) (a : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun s => modelCount ν a u s / powLog ν a s) atTop (𝓝 (1/ν)) := by
  apply powLog_ratio hν ((eventually_gt_atTop u⁻¹).mono (fun s hs => model_slope ν a hu hs))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  exact (div_self (growthRate_pos ν a hs).ne').symm

lemma model_sum_limit (hν : 0 < ν) (a : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun s => modelSum ν a u s / powLog ν a s) atTop (𝓝 (1/ν/ν)) := by
  apply powLog_ratio hν ((eventually_gt_atTop u⁻¹).mono (fun s hs => model_log_slope ν a hu hs))
  apply (model_count_limit hν a hu).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [growthRate,div_div_div_cancel_right₀ hs.ne']

end P23081.V3

