import BranchEnergy
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {R c t M : ℝ}

noncomputable def treeCap (R c t E : ℝ) (s : ℕ) := R^s * exp (-decay (c*t)*E)
noncomputable def treeRate := surface.real univ * ∫ w, gasPartner w

theorem treeRateNonneg : 0 ≤ treeRate := mul_nonneg measureReal_nonneg
  (integral_nonneg fun w => mul_nonneg (speed_pos w).le (exp_pos _).le)

theorem treeCapNonneg (hr : 0 ≤ R) (c t E : ℝ) (s : ℕ) : 0 ≤ treeCap R c t E s :=
  mul_nonneg (pow_nonneg hr _) (exp_pos _).le

theorem branchFlux (v w n : R3) (hn : ‖n‖ = 1) :
    |inner ℝ (v-w) n| ≤ (1+‖v‖^2)*speed w := by
  have ha := abs_real_inner_le_norm (v-w) n
  rw [hn,mul_one] at ha
  refine (ha.trans (norm_sub_le v w)).trans ?_
  unfold speed
  nlinarith [sq_nonneg (‖v‖-1),mul_nonneg (sq_nonneg ‖v‖) (norm_nonneg w)]

theorem capStep (hr : 0 ≤ R) (ht : c*t ≤ 1/16) (E : ℝ) (s : ℕ) (w : R3) :
    treeCap R c t (E+(1+‖w‖^2)) (s+1) ≤
      treeCap R c t E s * R * exp (-(5/16)*‖w‖^2) := by
  unfold treeCap
  rw [pow_succ,mul_add,exp_add]
  have he : exp (-decay (c*t)*(1+‖w‖^2)) ≤ exp (-(5/16)*‖w‖^2) := by
    apply exp_le_exp.mpr
    nlinarith [decayLower ht,mul_le_mul_of_nonneg_right (decayLower ht) (sq_nonneg ‖w‖)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (exp_pos _).le)
    (by positivity : 0 ≤ R^s*R)).trans_eq (by ring)

noncomputable def branchIntegral (d : ℝ) (p : GasTuple (s+1) → ℝ)
    (x : GasTuple s) (i : Fin s) :=
  ∫ w : R3, ∫ n, |inner ℝ ((x i).2-w) n| * |p (attachParticle d x i w n)| ∂surface

theorem branchBound (hr : 0 ≤ R) (ht : c*t ≤ 1/16) (hm : 0 ≤ M) (d : ℝ)
    (p : GasTuple (s+1) → ℝ) (x : GasTuple s) (i : Fin s)
    (hp : ∀ᵐ w : R3, ∀ᵐ n ∂surface, |p (attachParticle d x i w n)| ≤
      M * treeCap R c t (treeEnergy (attachParticle d x i w n)) (s+1)) :
    branchIntegral d p x i ≤
      (1+‖(x i).2‖^2) * (M * treeCap R c t (treeEnergy x) s * R) * treeRate := by
  let D := (1+‖(x i).2‖^2) * (M * treeCap R c t (treeEnergy x) s * R)
  have he : D * treeRate = ∫ w, surface.real univ * (D * gasPartner w) := by
    rw [integral_const_mul,integral_const_mul,treeRate]; ring
  rw [he]
  refine integral_mono_of_nonneg (Eventually.of_forall fun w => integral_nonneg fun n =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((gasPartnerInt.const_mul D).const_mul _) ?_
  filter_upwards [hp] with w hw
  rw [← smul_eq_mul,← integral_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun n =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)) (integrable_const _) ?_
  filter_upwards [hw,surfaceUnit] with n h hn
  rw [branchEnergy d x i w n hn] at h
  have hu := h.trans (mul_le_mul_of_nonneg_left (capStep hr ht (treeEnergy x) s w) hm)
  refine (mul_le_mul (branchFlux (x i).2 w n hn) hu (abs_nonneg _)
    (mul_nonneg (by positivity) (speed_pos _).le)).trans_eq ?_
  unfold D gasPartner
  ring
end P23081
