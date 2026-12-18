import DrawCut
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

variable {p u : GasTuple s → ℝ}

lemma draw_slope : 1 ≤ drawSlope := by
  have he : 1 ≤ 2*treeRadius := by linarith [treeRadiusOne]
  unfold drawSlope
  linarith [gasLogConstPos,log_nonneg he]

lemma draw_gap (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hs : 1 ≤ s) (x : GasTuple s)
    {z y : ℝ} (hz : 0 ≤ z) (hc : z ≤ drawCap δ s*y) (hy : y ≤ treeRadius^s) :
    entropyGap z (tupleDensity f t x) ≤
      drawSlope*(tupleWeight t x*|z-tupleDensity f t x|)+4*s*|log δ| * |z-y| := by
  have hp := hd.1
  have hb := hw.tuplePositive ht x
  have hw' : 1 ≤ drawSlope*tupleWeight t x := one_le_mul_of_one_le_of_one_le draw_slope
    (le_trans (by exact_mod_cast hs) (tupleWeightLower x t))
  rw [← mul_assoc]
  have hTR : 0 < treeRadius := zero_lt_one.trans_le treeRadiusOne
  by_cases h : z ≤ 2*y ∨ z ≤ tupleDensity f t x
  · refine (gapUpper hz hb hw' ?_).trans (le_add_of_nonneg_right (by positivity))
    intro hx
    refine hw.tupleRatio ht (by linarith [treeRadiusOne] : 1 ≤ 2*treeRadius) ?_ hx
    have he := h.resolve_right hx.not_ge
    rw [mul_pow]
    exact he.trans (mul_le_mul_of_nonneg_left hy (by norm_num) |>.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)))
  push Not at h
  have hk := hb.trans h.2
  have h1 := zero_lt_one.trans_le treeRadiusOne
  have hx : log (z/tupleDensity f t x) ≤ drawSlope*tupleWeight t x + 2*s*|log δ| := by
    have hl := log_le_log hk (hc.trans
      (mul_le_mul_of_nonneg_left hy (by unfold drawCap; positivity)))
    rw [drawCap,log_mul (by positivity) (by positivity),log_inv,log_pow,log_pow,log_pow] at hl
    rw [log_div hk.ne' hb.ne',abs_of_nonpos (log_nonpos hp.le hd.2),drawSlope,
      log_mul (by norm_num) h1.ne']
    have he := tupleWeightLower x t
    push_cast at hl
    linarith [hw.tupleLog ht x,mul_le_mul_of_nonneg_right he (log_nonneg treeRadiusOne),
      mul_nonneg ((Nat.cast_nonneg _).trans he) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      Nat.cast_nonneg (α := ℝ) s]
  refine (gapUpper hz hb (hw'.trans (le_add_of_nonneg_right (by positivity))) (fun _ => hx)).trans ?_
  have ha : |z-tupleDensity f t x| ≤ 2*|z-y| := by
    rw [abs_of_pos (sub_pos.mpr h.2)]
    linarith [h.1,le_abs_self (z-y)]
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*s*|log δ| by positivity)]

end P23081.V3

