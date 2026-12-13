import Frame
open MeasureTheory Real
namespace P23081

noncomputable def shift (u : R3) (t p : ℝ) :=
  (1/2 : ℝ) • (outgoing u t p - u)

theorem shift_sq (u : R3) (t p : ℝ) :
    ‖shift u t p‖^2 = ‖u‖^2 * sin (t/2)^2 := by
  rw [shift,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow,
    norm_sub_sq_real,out_sq,real_inner_comm u,out_dot]
  have he := cos_two_mul' (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  rw [he]
  linear_combination -(‖u‖^2/2) * sin_sq_add_cos_sq (t/2)

theorem shift_bound (u : R3) (t p : ℝ) : ‖shift u t p‖^2 ≤ ‖u‖^2*t^2/4 := by
  rw [shift_sq,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := t/2)) 2
  rw [sq_abs,sq_abs] at h
  linarith

theorem elastic_energy (x y : R3) (t p : ℝ) :
    ‖x + shift (x-y) t p‖^2 + ‖y - shift (x-y) t p‖^2 = ‖x‖^2 + ‖y‖^2 := by
  let j := shift (x-y) t p
  have hv : x-y + (2:ℝ) • j = outgoing (x-y) t p := by
    unfold j shift
    rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,add_sub_cancel]
  have h : ‖x-y + (2:ℝ) • j‖^2 = ‖x-y‖^2 := by rw [hv,out_sq]
  rw [norm_add_sq_real,real_inner_smul_right,inner_sub_left,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  change ‖x+j‖^2 + ‖y-j‖^2 = _
  rw [norm_add_sq_real,norm_sub_sq_real]
  linarith

noncomputable def jump (z : Phase) := shift (z.1.1-z.1.2) z.2.1 z.2.2

theorem jump_meas : Measurable jump := by
  let u := fun z : Phase => z.1.1-z.1.2
  let d := fun z => ‖u z‖ • sphereDir 0 0 - u z
  let x := fun z : Phase => ‖u z‖ • sphereDir z.2.1 z.2.2
  have hu : Continuous u := by unfold u; fun_prop
  have hd : Continuous d := (hu.norm.smul continuous_const).sub hu
  have hx : Continuous x := hu.norm.smul (sphere_cont.comp continuous_snd)
  have hi : Measurable (fun z => inner ℝ (x z) (d z)) := (hx.inner hd).measurable
  exact measurable_const.smul ((hx.measurable.sub
    (((measurable_const.mul hi).div (hd.norm.measurable.pow_const 2)).smul hd.measurable)).sub
      hu.measurable)

noncomputable def boltzmann (K : Kernel) : Elastic (collisionMeasure K) where
  v₁ z := z.1.1
  v₂ z := z.1.2
  jump := jump
  m₁ := measurable_fst.fst
  m₂ := measurable_fst.snd
  mj := jump_meas
  energy _ := elastic_energy _ _ _ _
  finite := jumpInt K jump jump_meas (fun _ => shift_bound _ _ _)
end P23081
