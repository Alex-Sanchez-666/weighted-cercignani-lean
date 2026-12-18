import CutMajorant
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b Q : ℝ → ℝ} {ν a u c C γ : ℝ}

lemma Angular.add_counts (h : Angular d b) {P : ℝ → ℝ}
    (hh : Below (H (beta d b)) P) (hj : Below (sumB (beta d b)) P) :
    Below (J (beta d b)) P := by
  obtain ⟨A,hA,ha⟩ := hh
  obtain ⟨B,hB,hb⟩ := hj
  refine ⟨A+2*B,by positivity,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop (0:ℝ)] with s hs ht hu
  linarith only [hs,ht,h.cut_upper hu]

theorem NearLog.profiles_at (h : NearLog d b ν a u c C) (hn : 0 < ν) (hu : ν < 2) :
    Comparable (H (beta d b)) (powLog ν a) ∧ Comparable (J (beta d b)) (powLog ν a) := by
  have hx : (2:ℝ)^ν < 4 := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hu
    norm_num at hh; exact hh
  obtain ⟨A,hA,hA'⟩ := exists_between hx
  obtain ⟨⟨⟨B,hB,hc⟩,h₁⟩,⟨hj,h₂⟩⟩ := h.orders hn
  have h₃ := (powLog_double ν a).eventually (gt_mem_nhds hA)
  have hp := lt_trans (by positivity : (0:ℝ) < 2^ν) hA
  have hh : Below (H (beta d b)) (powLog ν a) := by
    have he : 0 < 4-A := by linarith
    refine ⟨4*A/(4-A)*B,by positivity,?_⟩
    obtain ⟨R,hR⟩ := eventually_atTop.mp (hc.and h₃)
    filter_upwards [eventually_ge_atTop R,eventually_gt_atTop (1:ℝ)] with s hs ht
    rw [mul_assoc]
    refine h.majorant_bound (P:=fun x => B * powLog ν a x) hp hA' (zero_lt_one.trans ht) ?_
    intro x hh
    have hy := powLog_pos ν a (ht.trans_le hh)
    obtain ⟨hv,hk⟩ := hR x (hs.trans hh)
    refine ⟨(mul_pos hB hy).le,hv,?_⟩
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hy).mp hk).le hB.le
  refine ⟨⟨hh,h₁.trans ⟨1,zero_lt_one,Eventually.of_forall fun x => ?_⟩⟩,
    h.add_counts hh hj,h₂.trans ⟨1,zero_lt_one,Eventually.of_forall fun x => ?_⟩⟩
  · simpa using (h.cut_low x).1
  · simpa using (h.cut_low x).2

end P23081.V3

