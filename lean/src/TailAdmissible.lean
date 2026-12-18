import HotShare
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {e t τ c S H₀ : ℝ}

lemma share_class (ht : 1 < t) (hu : t ≤ 2) (hτ : 0 < τ)
    (hc : 0 < c) (hc' : c < 1-τ) (he : 0 < spareHeat d e t τ)
    (h₀ : payEntropy d t S τ < H₀) :
    ∀ᶠ R : ℝ in atTop, let a := hotShare d e t τ R
      Balanced d e R τ a t ∧ c ≤ 1-portion τ a ∧ exp (-(1/4)*R^2) ≤ a ∧
      d*log t + S*portion τ a + heat e R τ a ≤ H₀ := by
  have h₁ : Tendsto (fun R : ℝ => portion τ (hotShare d e t τ R)) atTop (𝓝 τ) := by
    simpa [portion] using (tendsto_const_nhds (x:=τ)).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul (share_vanish d e t τ))
  have h₂ := (show ContinuousAt (payEntropy d t S) τ by unfold payEntropy; fun_prop).tendsto.comp h₁
  have h₃ : Tendsto (fun R : ℝ => R^2*exp (-(1/4)*R^2)) atTop (𝓝 0) := by
    simpa using stretch_limit (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 2) 2

  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop |e - d/t^2|,
    h₁.eventually (gt_mem_nhds (show τ < 1-c by linarith)),
    h₂.eventually (gt_mem_nhds h₀),h₃.eventually
      (gt_mem_nhds (show 0 < spareHeat d e t τ / 4 by positivity))] with R hr hs hp hh hq
  dsimp only [comp_apply] at hp hh hq ⊢
  obtain ⟨ha,hb,hx⟩ := share_balance he (R:=R) (by nlinarith)
  refine ⟨⟨hr,hτ.le,ha,by linarith,ht.le,hu,hx⟩,by linarith,?_,?_⟩
  · exact le_of_mul_le_mul_left (hq.le.trans hb) (by nlinarith)
  unfold payEntropy at hh
  linarith only [hh,hx]

end P23081.V3

