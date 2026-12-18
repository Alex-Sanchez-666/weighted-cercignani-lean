import ThermalMoment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma M_mul_inv (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    √(√a)*√(√b) = √(√(a*b)) := by rw [Real.sqrt_mul ha,Real.sqrt_mul (Real.sqrt_nonneg a)]

lemma bell_collide (Q : Iso d) (p : Phase d) :
    tensor2 bell bell (collide Q p) = tensor2 bell bell p := by
  have h (p : Phase d) : tensor2 bell bell p = √(√(tensor2 maxwell maxwell p)) :=
    M_mul_inv _ _ (maxwell_pos _).le (maxwell_pos _).le
  rw [h,h,M_collide]

def perturb (u : Vel d → ℝ) (x : Vel d) := bell x * u x

variable {u : Vel d → ℝ}

lemma perturb_finite [NeZero d] (h : SqInt u) : FiniteTwo (perturb u) := by
  unfold FiniteTwo
  convert bell_weight.prod_int h using 1
  ext x
  unfold perturb
  ring

lemma perturb_variation (u : Vel d → ℝ) (p : Phase d) :
    variation (perturb u) maxwell p = tensor2 bell bell p * variation u anchorM p := by
  have he (x : Vel d) : bell x * anchorM x = maxwell x := by
    rw [anchorM,← mul_assoc,← sq,bell_sq,← sq,Real.sq_sqrt (maxwell_pos x).le]
  simp only [variation,tensor2,perturb,Pi.add_apply]
  rw [← he p.1,← he p.2]
  ring

theorem Invariant.perturb (hi : Invariant (variation u anchorM)) :
    Invariant (variation (V3.perturb u) maxwell) := by
  intro Q
  filter_upwards [hi Q] with p hp
  rw [comp_apply,perturb_variation,perturb_variation,bell_collide]
  exact congrArg (fun z => tensor2 bell bell p * z) hp

theorem perturb_zero (hd : 2 ≤ d) (hi : Invariant (variation u anchorM))
    (h : MomentFree (perturb u)) : u =ᵐ[volume] 0 := by
  filter_upwards [linear_equilibrium hd h hi.perturb] with x hx
  exact (mul_eq_zero.mp hx).resolve_left (bell_pos x).ne'

end P23081.V3

