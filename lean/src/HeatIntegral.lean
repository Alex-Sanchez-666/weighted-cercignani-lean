import HeatUniform
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
open Metric

def heatLocal (q : ℝ) (p : HeatParams) (x : Vel d) :=
  bracket q ‖x‖ * maxwell x * phi (heatStage p x / maxwell x)

lemma heat_local_cont (q : ℝ) : Continuous (uncurry (heatLocal (d:=d) q)) := by
  have hp : Continuous phi :=
    (Real.continuous_mul_log.sub continuous_id).add continuous_const
  have hb : Continuous (bracket q) := by
    unfold bracket
    exact (show Continuous (fun x : ℝ => 1+x^2) by fun_prop).rpow_const
      (fun x => Or.inl (by positivity))
  exact ((hb.comp continuous_snd.norm).mul (maxwell_cont.comp continuous_snd)).mul
    (hp.comp (heat_stage_cont.div (maxwell_cont.comp continuous_snd)
      (fun _ => (maxwell_pos _).ne')))

lemma heat_local_slice (q : ℝ) (p : HeatParams) :
    Continuous (heatLocal (d:=d) q p) := by
  have h := (heat_local_cont (d:=d) q).comp (show Continuous (fun x : Vel d => (p,x)) by fun_prop)
  simpa only [Function.comp_def,uncurry] using h

variable {ε : ℝ} {α : ℝ → ℝ}

theorem HeatPath.local_limit (h : HeatPath α ε) (d : ℕ) (q s : ℝ) :
    Tendsto (fun R => ∫ x in closedBall (0:Vel d) s, heatLocal q (stageAt α R) x)
      atTop (𝓝 (∫ x in closedBall (0:Vel d) s, heatLocal q (finalStage ε) x)) := by
  let v := heatLocal (d:=d) q (finalStage ε)
  have hc := heat_local_slice (d:=d) q (finalStage ε)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖v x‖ + 1)
  · exact Eventually.of_forall fun R => (heat_local_slice q _).aestronglyMeasurable
  · have hu := h.uniform (d:=d) (G:=heatLocal q) (heat_local_cont q) s
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with R hr
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have ht := hr x hx
    rw [dist_eq_norm,norm_sub_rev] at ht
    unfold v
    linarith [norm_le_norm_sub_add (heatLocal q (stageAt α R) x) (heatLocal q (finalStage ε) x)]
  · exact (hc.norm.add continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · filter_upwards with x
    exact ((heat_local_cont q).comp (continuous_id.prodMk (show Continuous (fun _ : HeatParams => x) from continuous_const))).continuousAt.tendsto.comp h.stages
end P23081.V3

