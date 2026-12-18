import HeatPaths
import PowerLogGrowth
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def coldCap (d : ℕ) (ε : ℝ) := -(d:ℝ)/2 * log (1-ε)

variable {ε H₀ : ℝ} {α : ℝ → ℝ}

lemma HeatPath.rare_log (h : HeatPath α ε) :
    Tendsto (fun R => α R * log (R^2)) atTop (𝓝 0) := by
  have hh := (powLog_growth (by norm_num : (0:ℝ) < 2) (-1)).inv_tendsto_atTop
  have hi := (h.limit.mul hh).mul_const 2
  rw [mul_zero,zero_mul] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  change α R * R^2 * (powLog 2 (-1) R)⁻¹ * 2 = α R * log (R^2)
  rw [powLog,Real.rpow_two,Real.rpow_neg_one,mul_inv,inv_inv,Real.log_pow]
  push_cast; field_simp

lemma HeatPath.cap_limit (h : HeatPath α ε) (d : ℕ) :
    Tendsto (fun R => heatCeiling d (α R) R) atTop (𝓝 (coldCap d ε)) := by
  have hv := h.temperature.log (by linarith [h.range.2] : 1-ε ≠ 0)
  have hm := ((tendsto_const_nhds (x:=(1:ℝ))).sub h.vanish).mul hv
  have hh := (hm.add h.rare_log).const_mul (-(d:ℝ)/2)
  simpa only [sub_zero,one_mul,add_zero] using hh

lemma small_fraction (d : ℕ) (h₀ : 0 < H₀) :
    ∃ ε ∈ Ioo (0:ℝ) (1/2), coldCap d ε < H₀ := by
  have hi : ContinuousAt (coldCap d) 0 := by
    unfold coldCap; fun_prop (disch := norm_num)
  have hj : coldCap d 0 < H₀ := by simpa [coldCap] using h₀
  have he := (hi.continuousWithinAt (s:=Ioi 0)).eventually (gt_mem_nhds hj)
  have hg : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hl : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/2 :=
    (show ∀ᶠ x in 𝓝 (0:ℝ), x < 1/2 from gt_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,hk,hh⟩ := (hg.and (hl.and he)).exists
  exact ⟨ε,⟨hε,hk⟩,hh⟩

lemma HeatPath.in_class (h : HeatPath α ε) (hd : 2 ≤ d)
    (h₀ : 0 < H₀) (hc : coldCap d ε < H₀) :
    ∀ᶠ R in atTop, Gas H₀ (heatTest (d:=d) (α R) R) := by
  filter_upwards [h.test,(h.cap_limit d).eventually (gt_mem_nhds hc)] with R hr hh
  exact hr.gas hd h₀ hh.le
end P23081.V3

