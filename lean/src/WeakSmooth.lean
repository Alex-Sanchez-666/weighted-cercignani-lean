import SmoothDual
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ}
def smallTest (q : Vel d → ℝ) (t : ℝ) (x : Vel d) := q (t⁻¹ • x)

lemma of_smooth_test [NeZero d] (hf : Integrable f) (hm : Measurable f)
    (hz : ∀ t, smoothG t f =ᵐ[volume] 0)
    {q : Vel d → ℝ} (hq : Continuous q) (hb : ∀ x, ‖q x‖ ≤ 1) :
    ∫ x, f x * q x = 0 := by
  have he : Integrable (tensor2 f maxwell) := hf.mul_prod M_int
  have hi (t : ℝ) : Integrable (pairTest t f (smallTest q t)) := by
    refine he.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · apply Measurable.aestronglyMeasurable; unfold pairTest smallTest; fun_prop
    · rw [pairTest,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have ht : Tendsto (fun t => ∫ p, pairTest t f (smallTest q t) p) atTop
      (𝓝 (∫ p : Phase d, tensor2 (fun v => f v * q v) maxwell p)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      fun t => (hi t).aestronglyMeasurable) ?_ he.norm ?_
    · exact Eventually.of_forall fun t => Eventually.of_forall fun p => by
        rw [pairTest,norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
    filter_upwards with p
    have hv : Tendsto (fun t : ℝ => t⁻¹ • (p.2 + t • p.1)) atTop (𝓝 p.1) := by
      have hw : Tendsto (fun t : ℝ => t⁻¹ • p.2 + p.1) atTop (𝓝 p.1) := by
        simpa using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (tendsto_const_nhds (x:=p.2))).add
          (tendsto_const_nhds (x:=p.1))
      apply hw.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [smul_add,inv_smul_smul₀ ht.ne']
    simpa only [pairTest,smallTest,tensor2,comp_def,mul_right_comm (f p.1) (q p.1)] using
      ((hq.tendsto _).comp hv).const_mul (f p.1 * maxwell p.2)
  have hzero (t : ℝ) : (∫ p, pairTest t f (smallTest q t) p) = 0 := by
    rw [← (dual_smooth (hi t)).2]
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
    filter_upwards [hz t] with x hx
    simp [hx]
  have heq : (∫ p : Phase d, tensor2 (fun v => f v * q v) maxwell p) =
      ∫ v, f v * q v := by
    simpa only [M_mass,mul_one] using integral_prod_mul (μ:=volume) (ν:=volume) (fun x => f x * q x) (maxwell (d:=d))
  simp only [hzero,heq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end P23081.V3

