import Peetre
open MeasureTheory Real Set Filter Topology
namespace P23081
noncomputable def partner (ν k : ℝ) (x y : R3) := M y * speed y^ν * ‖x-y‖^k

theorem partnerBound (ν : ℝ) {k : ℝ} (hk : -3 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, Integrable (partner ν k x) ∧
      (∫ y, partner ν k x y) ≤ C * speed x ^ k := by
  obtain ⟨B,hb,hbnd⟩ := maxwellBound (ν+|k|)
  let f := fun y => M y*speed y^(ν+|k|)
  have hf : Integrable f := weightInt _
  have hs : Integrable (singular k) := gaussianMoment hk one_pos
  have hi : 0 ≤ ∫ y, f y := by
    apply integral_nonneg
    intro y
    exact mul_nonneg (Mpos y).le (rpow_nonneg (speed_pos _).le _)
  have hj : 0 ≤ ∫ y, singular k y := by
    apply integral_nonneg
    intro y
    unfold singular; positivity
  refine ⟨1+(2:ℝ)^|k| * ((∫ y, f y)+B*exp 1*(∫ y, singular k y)),by positivity,?_⟩
  intro x
  let D := speed x^k*(2:ℝ)^|k|
  have hx := speed_pos x
  have hd : 0 ≤ D := by unfold D; positivity
  have h₂ := (hs.comp_sub_left x).const_mul (B*exp 1)
  have h₃ := (hf.add h₂).const_mul D
  have hbound (y : R3) : partner ν k x y ≤ D*(f y + B*exp 1*singular k (x-y)) := by
    have hy := speed_pos y
    have hm := Mpos y
    apply (mul_le_mul_of_nonneg_left (peetreSingular x y k)
      (by positivity : 0 ≤ M y * speed y^ν)).trans
    have he : M y*speed y^ν*(speed x^k*((2:ℝ)^|k| * speed y^|k|)*(1+exp 1*singular k (x-y))) =
        D*(f y + f y*exp 1*singular k (x-y)) := by
      unfold D f
      rw [rpow_add hy]
      ring
    rw [he]
    have hp : 0 ≤ singular k (x-y) := by unfold singular; positivity
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbnd y) (exp_pos 1).le) hp) _) hd
  have hp : Integrable (partner ν k x) := by
    apply h₃.mono'
    · unfold partner speed M gaussian; fun_prop
    filter_upwards with y
    have hn : 0 ≤ partner ν k x y :=
      mul_nonneg (mul_nonneg (Mpos y).le (rpow_nonneg (speed_pos y).le _)) (rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hbound y
  refine ⟨hp,(integral_mono hp h₃ (fun y => hbound y)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hf h₂,integral_const_mul,integral_sub_left_eq_self]
  unfold D
  linarith [rpow_pos_of_pos hx k]
end P23081
