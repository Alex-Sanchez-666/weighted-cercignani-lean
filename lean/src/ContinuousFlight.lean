import ContinuousStop
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : GasField} {T A : ℝ}

lemma flight_continuous (hc : GasControl g T A) (hT : T ≤ 1/16) (h : SliceCont g T) :
    Continuous fun p : CloudDomain T => duhamel g g p.1.val p.2.1 p.2.2 := by
  rw [← show (fun p : CloudDomain T => ∫ s in Ioc 0 T, stopped g p s) =
    (fun p : CloudDomain T => duhamel g g p.1.val p.2.1 p.2.2) from funext (stopped_eq g)]
  rw [continuous_iff_continuousAt]
  intro p
  let R := speed p.2.2+1
  have hv : ∀ᶠ y : CloudDomain T in 𝓝 p, speed y.2.2 < R :=
    (show Continuous fun y : CloudDomain T => speed y.2.2 by unfold speed; fun_prop).tendsto p
      |>.eventually (gt_mem_nhds (by unfold R; linarith))
  apply continuousAt_of_dominated (F := stopped g) (bound := fun _ => gasConstant*A*A*R)
  · refine Eventually.of_forall fun y => ?_
    have hx : Measurable fun s => back y.1.val s y.2.1 y.2.2 := by unfold back; fun_prop
    have hu : Measurable (history g y) :=
      gasQJoint hc.meas hc.meas measurable_id hx measurable_const
    exact (hu.indicator measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [hv] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ha := hc.pos
    have hg := gasConstantNonneg
    have hb := speed_pos y.2.2
    unfold stopped
    by_cases hz : s ∈ Ioc 0 y.1.val
    · rw [indicator_of_mem hz,Real.norm_eq_abs]
      have hj := gasQBound ha ha hc.bound hc.bound hT ⟨hs.1.le,hs.2⟩
        (back y.1.val s y.2.1 y.2.2) y.2.2
      exact hj.trans ((mul_le_of_le_one_right (by positivity)
        (flight_small (hs.2.trans hT) _ _)).trans
        (mul_le_mul_of_nonneg_left hy.le (by positivity)))
    rw [indicator_of_notMem hz,norm_zero]
    have := hb.trans hy
    positivity
  · exact integrable_const _
  exact stopped_cont hc hT h p

end P23081.V3

