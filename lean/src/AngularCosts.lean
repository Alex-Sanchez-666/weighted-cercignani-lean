import AngularUpper
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {r γ η θ : ℝ}

lemma mild_moment (hr : 1 ≤ r) (hu : η ≤ 2) (θ : ℝ) :
    momentCost η r θ ≤ r^2 * unitCost r θ := by
  rw [momentCost,unitCost,mul_min_of_nonneg _ _ (sq_nonneg _),mul_one]
  refine min_le_min ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))
  simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hr hu

theorem AngularFamily.log_bounds (a : AngularFamily d b) (ha : SecondBound d b) (γ : ℝ) :
    CostBounds (rawA d b γ) (rawK d b γ) id γ := by
  refine ⟨fun _ h => h,⟨4,by norm_num,?_⟩,(log_charge d b).kinetic_bound a ha γ⟩
  intro r hr
  have hx := zero_lt_one.trans_le hr
  have hi := integral_mono_ae ((log_charge d b).int a hx)
    (((basic_charge d b).int a hx).const_mul (4*r))
    ((beta_ae d (b r)).mono fun θ h => mild_log hr h)
  rw [integral_const_mul] at hi
  change r^γ * (∫ θ, logCost r θ ∂beta d (b r)) / r^2 * r ≤
    4 * (r^γ * ∫ θ, unitCost r θ ∂beta d (b r))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by positivity)) hx.le)
  exact le_of_eq (by ring)

theorem AngularFamily.exp_bounds (a : AngularFamily d b) (ha : SecondBound d b)
    (γ : ℝ) (hu : η ≤ 2) :
    CostBounds (rawA d b γ) (rawQ d b (momentCost η) γ) (fun _ => 1) γ := by
  refine ⟨fun _ _ => le_rfl,⟨1,one_pos,?_⟩,(moment_charge d b η).kinetic_bound a ha γ⟩
  intro r hr
  have hx := zero_lt_one.trans_le hr
  have hi := integral_mono ((moment_charge d b η).int a hx)
    (((basic_charge d b).int a hx).const_mul (r^2)) (mild_moment hr hu)
  rw [integral_const_mul] at hi
  rw [mul_one,one_mul,quotientCost,rawQ,div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hi (by positivity))
  change r^γ * (r^2 * H (beta d (b r)) r) ≤ r^γ * H (beta d (b r)) r * r^2
  exact le_of_eq (by ring)

end P23081.V3

