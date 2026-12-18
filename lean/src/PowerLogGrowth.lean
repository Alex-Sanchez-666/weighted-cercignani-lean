import SlopeAtInfinity
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν a s : ℝ}

def logSpeed (ν a s : ℝ) := ν+a/log s
def growthRate (ν a s : ℝ) := powLog ν a s / s

lemma logSpeed_limit (ν a : ℝ) : Tendsto (logSpeed ν a) atTop (𝓝 ν) := by
  have hi := (tendsto_const_nhds (x:=a)).div_atTop Real.tendsto_log_atTop
  simpa [logSpeed] using (tendsto_const_nhds (x:=ν)).add hi

lemma powLog_growth (hν : 0 < ν) (a : ℝ) : Tendsto (powLog ν a) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [exchange_log hν 0 a (show 0 < (max 1 B)⁻¹ by positivity)] with x hx
  rw [show powLog 0 0 x = 1 by simp [powLog],le_inv_mul_iff₀ (by positivity),mul_one] at hx
  exact (le_max_right _ _).trans hx

lemma growthRate_pos (ν a : ℝ) (hs : 1 < s) : 0 < growthRate ν a s := by
  have hi := Real.log_pos hs
  have ht := zero_lt_one.trans hs
  unfold growthRate powLog; positivity

lemma powLog_slope (ν a : ℝ) (hs : 1 < s) :
    HasDerivAt (powLog ν a) (growthRate ν a s * logSpeed ν a s) s := by
  have hi := Real.log_pos hs
  have ht := zero_lt_one.trans hs
  have hx := (hasDerivAt_id' s).rpow_const (p:=ν) (Or.inl ht.ne')
  have hy := (Real.hasDerivAt_log ht.ne').rpow_const (p:=a) (Or.inl hi.ne')
  convert hx.fun_mul hy using 1
  unfold growthRate logSpeed powLog
  rw [Real.rpow_sub ht,Real.rpow_sub hi,Real.rpow_one,Real.rpow_one]
  field_simp

theorem powLog_ratio {F u : ℝ → ℝ} {L : ℝ} (hν : 0 < ν)
    (hf : ∀ᶠ s in atTop, HasDerivAt F (u s) s)
    (hu : Tendsto (fun s => u s / growthRate ν a s) atTop (𝓝 L)) :
    Tendsto (fun s => F s / powLog ν a s) atTop (𝓝 (L/ν)) := by
  refine slope_ratio_limit hf ((eventually_gt_atTop (1:ℝ)).mono
    (fun s hs => powLog_slope ν a hs)) ?_ (powLog_growth hν a) ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ),
      (logSpeed_limit ν a).eventually (lt_mem_nhds hν)] with s hs hp
    exact mul_pos (growthRate_pos ν a hs) hp
  simpa only [div_mul_eq_div_div] using
    hu.div (logSpeed_limit ν a) hν.ne'

end P23081.V3

