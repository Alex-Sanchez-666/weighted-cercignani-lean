import BeltSpikes
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ Γ ν q A : ℝ}

lemma bracket_bound (hq : 0 ≤ q) (hb : q ≤ Γ) (x : ℝ) (hx : 0 ≤ x) :
    bracket q x ≤ 2^Γ * (max 1 x)^q := by
  have h := le_max_left (1:ℝ) x
  have hh : √(1+x^2) ≤ 2*max 1 x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [one_le_pow₀ h (n:=2),pow_le_pow_left₀ hx (le_max_right (1:ℝ) x) 2]
  rw [bracket_repr]
  refine (Real.rpow_le_rpow (sqrt_nonneg _) hh hq).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb)
    (by positivity)

lemma belt_fit (hγ : γ ≤ Γ) (hn : ν ≤ 2) (h : 2 ≤ γ+ν) :
    Fits (bracket (γ+ν-2)) (power (γ+ν)) (power (γ+ν)) (fun x => x^2) γ (2^Γ) := by
  have hb := bracket_bound (sub_nonneg.mpr h) (by linarith : γ+ν-2 ≤ Γ)
  have he (x : ℝ) (hx : 0 ≤ x) :
      bracket (γ+ν-2) x * (max 1 x)^2 ≤ 2^Γ * power (γ+ν) (max 1 x) := by
    refine (mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg _)).trans_eq ?_
    rw [mul_assoc,← Real.rpow_two,← Real.rpow_add (by positivity),power,sub_add_cancel]
  refine ⟨by positivity,he,he,fun x hx => ?_⟩
  exact (hb x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)) (by positivity))

lemma belt_ratio (f : Density d) (ha : 2 ≤ A) :
    RatioBound f (fun _ => 0) 1 A (fun x => x^2) := by
  apply ratio_charge (fun _ h => one_le_pow₀ h) ha le_rfl
  intro v hv hf
  simpa only [mul_zero,add_zero] using ratio_tail ha hf hv.le 1

end P23081.V3

