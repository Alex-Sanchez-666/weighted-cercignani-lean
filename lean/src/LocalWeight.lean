import PartnerDecay
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

open Metric

theorem localWeight (k R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : R3 → ℝ, Continuous f →
      localEnergy k f (closedBall 0 R) ≤ C * ∫ x in closedBall (0:R3) R, f x^2 := by
  have hc : Continuous (velocityDensity k) :=
    (show Continuous M by unfold M gaussian; fun_prop).mul (speedPowerContinuous k)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:R3) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro f hf
  rw [← integral_const_mul]
  have hi := (hf.pow 2).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0:R3) R)
  apply integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (velocityDensityPos k x).le (sq_nonneg (f x)))
    (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact le_trans (le_abs_self _) (by
    rw [← Real.norm_eq_abs]; exact (hC x hx).trans (by linarith [le_abs_self C]))

theorem localSplit (hr : 1 ≤ R) (hi : Integrable (fun x => velocityDensity k x * g x^2)) :
    localEnergy k g unitSpeed ≤ localEnergy k g (closedBall 0 (R+1)) ∧
    energy k g ≤ localEnergy k g (outerSpeed (R+1)) + localEnergy k g (closedBall 0 (R+1)) := by
  have hm {S : Set R3} (hs : S ⊆ closedBall 0 (R+1)) :
      localEnergy k g S ≤ localEnergy k g (closedBall 0 (R+1)) :=
    setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun x =>
      mul_nonneg (velocityDensityPos k x).le (sq_nonneg _)) (Eventually.of_forall fun _ h => hs h)
  refine ⟨hm (closedBall_subset_closedBall (by linarith)),?_⟩
  have hh : energy k g = localEnergy k g (outerSpeed (R+1)) +
      localEnergy k g (outerSpeed (R+1))ᶜ := (integral_add_compl (outerMeas _) hi).symm
  rw [hh]
  refine add_le_add le_rfl (hm ?_)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  change ¬ R+1 ≤ ‖x‖ at hx
  exact (lt_of_not_ge hx).le
end P23081
