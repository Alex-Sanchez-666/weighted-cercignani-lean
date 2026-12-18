import WeakSmooth
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
variable {f : Vel d → ℝ}

theorem smooth_injective [NeZero d] (hf : Integrable f) (hm : Measurable f)
    (hz : ∀ t, smoothG t f =ᵐ[volume] 0) : f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp
  let q := fun (t : ℝ) (x : Vel d) => exp (-(|t| * infDist x S))
  have hq (t) : Continuous (q t) :=
    Real.continuous_exp.comp ((continuous_const (y:=|t|)).mul (continuous_infDist_pt S)).neg
  have hb (t x) : ‖q t x‖ ≤ 1 := by
    unfold q
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (abs_nonneg _) infDist_nonneg)
  have ht : Tendsto (fun t => ∫ x, f x * q t x) atTop (𝓝 (∫ x, S.indicator f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      fun t => (hm.mul (hq t).measurable).aestronglyMeasurable) ?_ hf.norm ?_
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb _ _)
    filter_upwards with x
    by_cases hx : x ∈ S
    · simp [hx,q,infDist_zero_of_mem hx]
    have hx' := (infDist_pos_iff_notMem_closure h).mp (by rwa [hS.closure_eq] : x ∉ closure S)
    have hs : Tendsto (fun t : ℝ => |t| * infDist x S) atTop atTop :=
      (tendsto_abs_atTop_atTop).atTop_mul_const hx'
    simpa only [q,comp_def,mul_zero,indicator_of_notMem hx] using
      (tendsto_exp_neg_atTop_nhds_zero.comp hs).const_mul (f x)
  simp only [integral_indicator hS.measurableSet,fun t => of_smooth_test hf hm hz (hq t) (hb t)] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end P23081.V3

