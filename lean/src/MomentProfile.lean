import ExponentialTail
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {γ η r x y : ℝ}

lemma raw_gain (d : ℕ) (b : Kernel) (γ η : ℝ) (hr : 0 < r) :
    rawQ d b (momentCost η) γ r = r^2 * gain (beta d (b r)) γ η r := by
  rw [truncate_kick γ η r hr,rawQ]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by dsimp only; rw [momentCost,mul_pow,min_comm]

lemma half_scale {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ 2*y) : x^e ≤ 2 * y^e := by
  refine (Real.rpow_le_rpow hx.le h he).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy.le]
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he'
  rw [Real.rpow_one] at hh
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem Angular.moment_profile (h : Angular d b) (γ : ℝ) (hη : 0 < η) (hu : η ≤ 2) :
    Profile (rawQ d (fun _ => b) (momentCost η) γ) := by
  have hi (x : ℝ) (hx : 1 ≤ x) :
      rawQ d (fun _ => b) (momentCost η) γ x =
      x^(γ+η)* H (beta d b) (x^(1-η/2)) := by
    have hx' : 0 < x := by linarith
    rw [raw_gain _ _ _ _ hx',gain,Real.rpow_sub hx',Real.rpow_two]
    field_simp
  have hc : 1 ≤ (2:ℝ)^|γ+η| * 2^2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (abs_nonneg _)) (by norm_num)
  refine ⟨(moment_charge d _ η).raw_meas h.family γ,?_,_,hc,?_⟩
  · intro x hx
    have hx' : 0 < x := by linarith
    rw [hi _ hx]
    exact mul_pos (by positivity) (positive_cost h.second h.nonzero (by positivity)).1
  intro x y hx hy h₁ h₂
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  rw [hi _ hx,hi _ hy,mul_mul_mul_comm ((2:ℝ)^|γ+η|)]
  have hh := half_scale (by linarith : 0 ≤ 1-η/2) (by linarith) hx' hy' h₁
  exact mul_le_mul (power_close _ hx hy h₁ h₂)
    ((mono_H h.second (by positivity) hh).trans (angular_scale h.second _ 2 (by norm_num)).1)
    (positive_cost h.second h.nonzero (by positivity)).1.le (by positivity)

end P23081.V3

