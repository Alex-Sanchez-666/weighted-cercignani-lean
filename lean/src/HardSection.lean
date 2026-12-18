import GasDiss
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def hardSection : Kernel where
  γ := 1
  soft := by norm_num
  b := fun _ => 1/4
  meas := measurable_const
  pos := by intros; norm_num
  angular := by
    have hc : Continuous (fun t => t^2 * folded (fun _ => 1/4) t) := by unfold folded; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  active := by
    have hp : 0 < π/2 := by positivity
    rw [← intervalIntegral.integral_of_le hp.le]
    apply intervalIntegral.integral_pos hp
    · unfold folded; fun_prop
    · intro t ht
      have := sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2,pi_pos])
      unfold folded
      positivity
    refine ⟨π/2,right_mem_Icc.mpr hp.le,?_⟩
    unfold folded
    rw [sin_pi_div_two]
    positivity

theorem hardFold (t : ℝ) : folded hardSection.b t = sin t/2 := by
  unfold folded hardSection
  dsimp
  ring

noncomputable def broad (x : R3) := exp (-(1/64)*‖x‖^2)
noncomputable def broadSpeed (v : R3) := speed v*broad v
noncomputable def broadPair (z : Phase) := broadSpeed z.1.1*broadSpeed z.1.2

theorem broadInt : Integrable broad := by
  unfold broad
  simpa using gaussianMoment (by norm_num : (-3:ℝ)<0) (by norm_num : (0:ℝ)<1/64)

theorem broadSpeedInt : Integrable broadSpeed := by
  have hi := gaussianMoment (by norm_num : (-3:ℝ)<1) (by norm_num : (0:ℝ)<1/64)
  unfold broadSpeed speed
  simpa [broad,add_mul,Pi.add_def] using broadInt.add hi

theorem broadPairInt : Integrable broadPair base := by
  have hi := (broadSpeedInt.mul_prod broadSpeedInt).mul_prod (integrable_const (μ := angles) (1:ℝ))
  unfold broadPair base
  simpa only [mul_one] using hi

theorem splitPairY {t : ℝ} (ht : t ∈ Icc 0 (1/16)) (x v w : R3) :
    exp (-(1/16)*pairY t x v w) ≤ broad x*(broad v*broad w) := by
  have hx := norm_add_le (x-t • v) (t • v)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at hx
  have hu : ‖x‖ ≤ ‖x-t • v‖+‖v‖ := hx.trans (add_le_add le_rfl
    (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.2])))
  have hv := pow_le_pow_left₀ (norm_nonneg _) hu 2
  unfold broad pairY cloudY
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  linarith [sq_nonneg ‖x-t • v‖,sq_nonneg ‖v‖,sq_nonneg (‖x-t • v‖-‖v‖),sq_nonneg ‖x-t • w‖,sq_nonneg ‖w‖]
end P23081
