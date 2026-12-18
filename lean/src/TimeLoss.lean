import TimeDrop
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace TimeMesh
variable {a b : ℝ} {H : ℝ → ℝ} {D : ℝ → ℝ≥0∞}

theorem total_drop (h : a ≤ b) (hf : Falling H a b)
    (hc : AbsolutelyContinuousOnInterval H a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), D t ≤ ENNReal.ofReal (-deriv H t)) :
    (∫⁻ t in Ioc a b, D t) ≤ ENNReal.ofReal (H a-H b) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  let F := fun n => grid a b n (rateDown H a b n)
  have hm (n : ℕ) : Measurable (F n) := grid_meas _ _ _ _
  have hu : Tendsto (fun n => ∫⁻ t in Ioc a b, F n t) atTop
      (𝓝 (ENNReal.ofReal (H a-H b))) := by
    simp only [F,drop_grid h]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (descent_limit h hf hc)
  refine le_trans ?_ ((lintegral_liminf_le hm).trans_eq hu.liminf_eq)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hf,hd] with x hx hd hx'
  have hi : Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (-deriv H x))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp (speed_limit h hx hd.1).neg).congr' ?_
    refine Eventually.of_forall fun n => ?_
    obtain ⟨hs,ht⟩ := pick_ok h hx n
    exact (grid_at h hs ht (rateDown H a b n)).symm
  exact hx'.trans_eq hi.liminf_eq.symm

lemma Falling.restrict {x y : ℝ} (hf : Falling H a b) (hx : a ≤ x) (hy : y ≤ b) :
    Falling H x y := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hx hy) hf

lemma ac_restrict {x y : ℝ} (hc : AbsolutelyContinuousOnInterval H a b)
    (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) : AbsolutelyContinuousOnInterval H x y := by
  apply hc.mono
  rw [uIcc_of_le hxy,uIcc_of_le (hx.trans (hxy.trans hy))]
  exact Icc_subset_Icc hx hy

end TimeMesh

end P23081.V3

