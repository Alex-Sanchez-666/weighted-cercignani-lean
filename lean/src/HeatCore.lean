import HeatIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
open Metric

variable {ε s : ℝ} {α : ℝ → ℝ}

lemma final_heat (ε q : ℝ) (x : Vel d) :
    heatLocal q (finalStage ε) x = bracket q ‖x‖ * maxwell x *
      phi (cool (finalScale ε) x / maxwell x) := by
  simp [heatLocal,heatStage,finalStage]

lemma heat_local_pos [NeZero d] (he : ε ∈ Ioo (0:ℝ) (1/2)) (q : ℝ) (hs : 0 < s) :
    0 < ∫ x in closedBall (0:Vel d) s, heatLocal q (finalStage ε) x := by
  let g := heatLocal (d:=d) q (finalStage ε)
  have hm : Continuous g := heat_local_slice q _
  have hp : 0 < 1-ε := by linarith [he.2]
  have ht : 1 < finalScale ε := by
    rw [finalScale,one_lt_inv₀ (Real.sqrt_pos.mpr hp)]
    nlinarith [Real.sq_sqrt hp.le,he.1,Real.sqrt_nonneg (1-ε)]
  have h₁ : ∀ x, 0 ≤ g x := by
    intro x; unfold g; rw [final_heat]
    exact mul_nonneg (mul_pos ((bracket_radial q).positive _ (norm_nonneg _)) (maxwell_pos _)).le
      (phi_nonneg (div_nonneg (cool_pos (zero_lt_one.trans ht) _).le (maxwell_pos _).le))
  have h₂ : 0 < g 0 := by
    unfold g; rw [final_heat]
    apply mul_pos (mul_pos ((bracket_radial q).positive _ (norm_nonneg _)) (maxwell_pos _))
    apply phi_strict
    rw [one_lt_div (maxwell_pos _),cool,smul_zero]
    exact lt_mul_of_one_lt_left (maxwell_pos _) (one_lt_pow₀ ht (NeZero.ne d))
  have hi := hm.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall (0:Vel d) s)
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall h₁) hi]
  have hm' : MeasurableSet (support g) := hm.measurable (measurableSet_singleton (0:ℝ)).compl
  rw [Measure.restrict_apply hm']
  have hs' : support g ∩ closedBall 0 s ∈ 𝓝 (0:Vel d) := by
    apply inter_mem _ (closedBall_mem_nhds _ hs)
    exact (show ∀ᶠ x in 𝓝 (0:Vel d), 0 < g x from
      hm.continuousAt.eventually (lt_mem_nhds h₂)).mono (fun _ hx => hx.ne')
  obtain ⟨r,hr,hk⟩ := Metric.mem_nhds_iff.mp hs'
  exact (volBall_pos d (by positivity : 0 < r/2)).trans_le (measure_mono
    ((closedBall_subset_ball (by linarith : r/2 < r)).trans hk))

theorem HeatPath.core [NeZero d] (h : HeatPath α ε) (he : 0 < ε) (q : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R in atTop,
      ENNReal.ofReal b ≤ entropy (bracket q) (heatTest (d:=d) (α R) R) := by
  have hv := heat_local_pos (d:=d) ⟨he,h.range.2⟩ q zero_lt_one
  obtain ⟨b,hb,hb'⟩ := exists_between hv
  refine ⟨b,hb,?_⟩
  filter_upwards [h.test,(h.local_limit d q 1).eventually (lt_mem_nhds hb')] with R hr ht
  have hi := (heat_local_slice (d:=d) q (stageAt α R)).continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall (0:Vel d) 1)
  have hn : ∀ x : Vel d, 0 ≤ heatLocal q (stageAt α R) x := fun x =>
    mul_nonneg (mul_pos ((bracket_radial q).positive _ (norm_nonneg x)) (maxwell_pos _)).le
      (phi_nonneg (div_nonneg (hr.pos x).le (maxwell_pos _).le))
  apply (ENNReal.ofReal_le_ofReal ht.le).trans
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  exact setLIntegral_le_lintegral _ _
end P23081.V3

