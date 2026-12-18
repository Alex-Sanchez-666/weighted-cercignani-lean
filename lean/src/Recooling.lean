import RareComparison
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def recool (d : ℕ) (e R p : ℝ) :=
  √((1-portion 0 p)*d / (d-heat e R 0 p))

variable {ρ η e p R : ℝ}

lemma rare_portion (hr : 0 < ρ) (he : 0 < η) :
    Tendsto (fun R => portion 0 (rare ρ η R)) atTop (𝓝 0) := by
  simpa [portion] using (tendsto_const_nhds (x:=(2:ℝ))).mul (rare_vanish hr he)

lemma rare_heat (hr : 0 < ρ) (he : 0 < η) (e : ℝ) :
    Tendsto (fun R => heat e R 0 (rare ρ η R)) atTop (𝓝 0) := by
  have h := ((rare_portion hr he).mul (tendsto_const_nhds (x:=e))).add
    ((tendsto_const_nhds (x:=(2:ℝ))).mul (stretch_limit hr he 2))
  simp only [zero_mul,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with R
  unfold heat rare
  ring

lemma recool_limit (hd : 0 < (d:ℝ)) (hr : 0 < ρ) (he : 0 < η) (e : ℝ) :
    Tendsto (fun R => recool d e R (rare ρ η R)) atTop (𝓝 1) := by
  have ht := tendsto_const_nhds (x:=(d:ℝ)) (f:=(atTop : Filter ℝ))
  have hi := ((((tendsto_const_nhds (x:=(1:ℝ))).sub (rare_portion hr he)).mul ht).div
    (ht.sub (rare_heat hr he e)) (by linarith)).sqrt
  simpa only [sub_zero,one_mul,div_self hd.ne',Real.sqrt_one] using hi

lemma recool_identity (hd : 0 < (d:ℝ)) (hm : portion 0 p < 1)
    (hh : heat e R 0 p < d) (hs : portion 0 p * d ≤ heat e R 0 p) :
    1 ≤ recool d e R p ∧ (1-portion 0 p)*(d/(recool d e R p)^2)+heat e R 0 p = d := by
  have hc := sub_pos.mpr hm
  have hv := sub_pos.mpr hh
  have hi : 1 ≤ (1-portion 0 p)*d / (d-heat e R 0 p) := by
    rw [le_div_iff₀ hv]; linarith
  unfold recool
  constructor
  · simpa using Real.sqrt_le_sqrt hi
  rw [Real.sq_sqrt (zero_le_one.trans hi)]
  field_simp
  ring

end P23081.V3

