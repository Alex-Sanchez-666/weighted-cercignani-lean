import OuterShape
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F L b : ℝ → ℝ} {s u : ℝ}

lemma outer_model (hf : KickShape F) (hl : outerShape F L) (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ s in atTop, L s * log s ≤ 4 * modelCost F 0 s u ∧
      modelCost F 0 s u ≤ 4 * (L s * log s) := by
  filter_upwards [split_scale hu hu',hl] with s hs h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hs
  have hp := zero_lt_one.trans_le h₀
  have hr := zero_le_one.trans h.1
  have hi := (inv_model_bound (s:=s) (L:=L s) (U:=3*L s) hf (by positivity) h₃
    (fun θ hx => ⟨h.2.2 θ hx.1.le,h.2.1 θ
      (interval_front hu' ⟨by exact lt_trans (by positivity) hx.1,hx.2⟩)⟩)).1
  have hj := (inv_model_bound (s:=s) (L:=0) (U:=3*L s) hf (by positivity) h₂
    (fun θ hx => ⟨hf.nonneg _,h.2.1 θ
      (interval_front hu' ⟨by exact lt_trans (by positivity) hx.1,hx.2⟩)⟩)).2
  rw [unit_low _ hp,Real.rpow_zero] at hj
  constructor
  · linarith only [hi,mul_le_mul_of_nonneg_left h₄ hr]
  linarith only [hj,mul_le_mul_of_nonneg_left h₅ hr,one_le_mul_of_one_le_of_one_le h.1 h₁]

theorem PowerAngular.outer (h : PowerAngular d b 0) (hf : KickShape F)
    (hl : outerShape F L) :
    Comparable (angularValue (beta d b) F) (fun s => L s * log s) := by
  obtain ⟨u,c,C,hu,hu',hc,hC,hcomp⟩ := h.near
  have hm := h.mass_strict
  have hi := outer_model hf hl hu hu'
  constructor
  · refine ⟨4*C + (3/u^2)*secondMass d b,by positivity,?_⟩
    filter_upwards [hi,hl,tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with s hs hh ht
    have hp := zero_lt_one.trans_le hh.1
    apply (compare_high hf h.toAngular s hu hu' h.range.2 (fun θ hx => (hcomp θ hx).2)
      (show 0 ≤ 3*L s by positivity) hh.2.1).trans
    rw [add_mul]
    apply add_le_add (by linarith only [mul_le_mul_of_nonneg_left hs.2 hC.le])
    rw [show 3*L s/u^2*secondMass d b = (3/u^2*secondMass d b)*L s by ring]
    apply mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le ht) (by positivity)
  refine ⟨4/c,by positivity,?_⟩
  filter_upwards [hi] with s hs
  have hj := compare_low hf h.toAngular s hu.le hu' h.range.2 (fun θ hx => (hcomp θ hx).1)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left hs.1 hc.le,hj]

end P23081.V3

