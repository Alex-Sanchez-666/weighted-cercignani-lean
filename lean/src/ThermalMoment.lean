import ThermalScale
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma bell_decay (x : Vel d) : bell x^2 ≤ exp (-(1/4)*‖x‖^2) := by
  rw [bell_sq,Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le,(maxwell_upper x).trans_eq ?_⟩
  rw [sq (exp _),← exp_add]
  congr 1
  ring

lemma bell_moment [NeZero d] (k : ℕ) : Integrable (fun x : Vel d => ‖x‖^k * bell x^2) := by
  have hi := gaussian_moment (d:=d) (p:=(k:ℝ)) (t:=1/4)
    (by have := (Nat.cast_pos (α:=ℝ)).mpr (NeZero.pos d); linarith [Nat.cast_nonneg (α:=ℝ) k])
    (by norm_num)
  rw [show (fun x : Vel d => ‖x‖^(k:ℝ) * exp (-(1/4)*‖x‖^2)) =
          (fun x : Vel d => ‖x‖^k * exp (-(1/4)*‖x‖^2)) by ext; rw [Real.rpow_natCast]] at hi
  apply hi.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x‖^k * bell x^2)]
  exact mul_le_mul_of_nonneg_left (bell_decay x) (by positivity)

lemma bell_sqInt [NeZero d] : SqInt (bell (d:=d)) := by
  refine ⟨bell_cont.measurable,?_⟩
  simpa using bell_moment (d:=d) 0

lemma bell_weight [NeZero d] : SqInt (fun x : Vel d => weight2 x * bell x) := by
  have h₀ := bell_sqInt (d:=d)
  have h₁ : SqInt (fun x : Vel d => ‖x‖^2 * bell x) := by
    refine ⟨by fun_prop,?_⟩
    simp only [mul_pow,← pow_mul,show 2*2=4 by rfl]
    exact bell_moment 4
  simpa only [weight2,add_mul,one_mul,Pi.add_def] using h₀.add h₁

end P23081.V3

