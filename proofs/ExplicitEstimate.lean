import JumpMoment
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

open scoped NNReal ContDiff

theorem explicitEstimate (K : Kernel) {L : ℝ≥0} (hl : LipschitzWith L h)
    (he : ∀ x, |e*h x| ≤ 1/2) :
    sphereD K (fun x => M x * perturb h e x) ∈
      Icc 0 (9/4*e^2*(L:ℝ)^2*angularMoment K.b*relativeMoment K.γ) := by
  let p := perturb h e
  have hm : Measurable p := measurable_const.add (measurable_const.mul hl.continuous.measurable)
  have hM : Measurable M := by unfold M gaussian; fun_prop
  rw [sphereDEq K (hM.mul hm),dissipation]
  have hb (x : R3) : bounded (p x) := by
    unfold bounded p perturb
    constructor <;> linarith [(abs_le.mp (he x)).1,(abs_le.mp (he x)).2]
  have aux (x y : R3) : |p x-p y| ≤ |e| *((L:ℝ)*‖x-y‖) := by
    have hu := hl.dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at hu
    rw [show p x-p y=e*(h x-h y) by unfold p perturb; ring,abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have ht (z : Phase) :
      0 ≤ integrand p z ∧ integrand p z ≤ (9*e^2*(L:ℝ)^2)*‖jump z‖^2 := by
    have h1 := aux (z.1.1+jump z) z.1.1
    have h2 := aux (z.1.2-jump z) z.1.2
    rw [add_sub_cancel_left] at h1
    rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h2
    obtain ⟨ha,hq⟩ := productBound (hb z.1.1) (hb z.1.2) (hb (z.1.1+jump z)) (hb (z.1.2-jump z))
      (t := 2*(|e| *((L:ℝ)*‖jump z‖))) (by linarith) (by linarith)
    refine ⟨ha,hq.trans_eq ?_⟩
    simp only [mul_pow,sq_abs]
    ring
  have hi : Integrable (fun z => ‖jump z‖^2) (collisionMeasure K) := (boltzmann K).finite
  have hu := hi.const_mul (9*e^2*(L:ℝ)^2)
  have hj : Integrable (integrand p) (collisionMeasure K) := by
    refine hu.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have ha := jump_meas
      unfold integrand diss
      apply Measurable.aestronglyMeasurable
      fun_prop
    rw [Real.norm_eq_abs,abs_of_nonneg (ht z).1]
    exact (ht z).2
  refine ⟨integral_nonneg (fun z => (ht z).1),(integral_mono hj hu (fun z => (ht z).2)).trans ?_⟩
  rw [integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left (jumpMomentBound K) (by positivity : 0 ≤ 9*e^2*(L:ℝ)^2)]
end P23081
