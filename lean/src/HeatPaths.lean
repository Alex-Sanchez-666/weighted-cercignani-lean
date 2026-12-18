import ThermalGas
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def bulkShare (ε R : ℝ) := ε/R^2
def rareShare (R : ℝ) := (R^4)⁻¹

structure HeatPath (α : ℝ → ℝ) (ε : ℝ) : Prop where
  limit : Tendsto (fun R => α R * R^2) atTop (𝓝 ε)
  range : 0 ≤ ε ∧ ε < 1/2
  low : ∀ᶠ R in atTop, rareShare R ≤ α R

variable {ε : ℝ} {α : ℝ → ℝ}

lemma inv_square : Tendsto (fun R : ℝ => (R^2)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0) (α:=ℝ)).inv_tendsto_atTop

lemma bulk_path (he : ε ∈ Ioo (0:ℝ) (1/2)) : HeatPath (bulkShare ε) ε := by
  refine ⟨?_,⟨he.1.le,he.2⟩,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    exact (div_mul_cancel₀ _ (by positivity : R^2 ≠ 0)).symm
  filter_upwards [inv_square.eventually (gt_mem_nhds he.1),eventually_gt_atTop (0:ℝ)]
    with R hh hr
  rw [rareShare,bulkShare,le_div_iff₀ (by positivity),show (R^4)⁻¹*R^2 = (R^2)⁻¹ by field_simp]
  exact hh.le

lemma rare_path : HeatPath rareShare 0 := by
  refine ⟨inv_square.congr' ?_,⟨le_rfl,by norm_num⟩,Eventually.of_forall fun _ => le_rfl⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  unfold rareShare; field_simp

lemma HeatPath.test (h : HeatPath α ε) : ∀ᶠ R in atTop, HeatTest (α R) R := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),h.low,h.limit.eventually (gt_mem_nhds h.range.2)]
    with R hr hl ha hb
  have hp := zero_lt_one.trans_le hr
  have hi : 0 < rareShare R := by unfold rareShare; positivity
  refine heat_test (hi.trans_le ha) hr hl ?_ hb.le
  apply le_trans _ (Real.log_le_log hi ha)
  rw [rareShare,Real.log_inv,Real.log_pow]
  push_cast; linarith

lemma HeatPath.vanish (h : HeatPath α ε) : Tendsto α atTop (𝓝 0) := by
  have hh := h.limit.mul inv_square
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  field_simp

lemma HeatPath.temperature (h : HeatPath α ε) :
    Tendsto (fun R => coldVar (α R) R) atTop (𝓝 (1-ε)) := by
  have hi := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub h.limit).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub h.vanish) (by norm_num)
  simpa only [sub_zero,div_one] using hi
end P23081.V3

