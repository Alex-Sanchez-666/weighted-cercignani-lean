import Kernel
open MeasureTheory Real
namespace P23081

noncomputable def refl (d x : R3) := x - (2 * inner ℝ x d / ‖d‖^2) • d

theorem refl_dot (d x y : R3) : inner ℝ (refl d x) (refl d y) = inner ℝ x y := by
  by_cases h : d = 0
  · simp [refl,h]
  have hn := norm_ne_zero_iff.mpr h
  unfold refl
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm y d]
  field_simp
  ring

theorem refl_sq (d x : R3) : ‖refl d x‖^2 = ‖x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using refl_dot d x x

theorem refl_send (x y : R3) (h : ‖x‖^2 = ‖y‖^2) : refl (x-y) x = y := by
  by_cases he : x = y
  · simp [refl,he]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  have hc : 2 * inner ℝ x (x-y) / ‖x-y‖^2 = 1 := by
    apply (div_eq_one_iff_eq (pow_ne_zero 2 hn)).mpr
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real]
    linarith
  rw [refl,hc,one_smul,sub_sub_cancel]

noncomputable def sphereDir (t p : ℝ) : R3 :=
  WithLp.toLp 2 ![cos t,sin t*cos p,sin t*sin p]

theorem sphere_sq (t p : ℝ) : ‖sphereDir t p‖^2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [sphereDir,Real.norm_eq_abs,sq_abs]
  simp only [mul_pow,sq_abs]
  linear_combination (sin t)^2 * sin_sq_add_cos_sq p + sin_sq_add_cos_sq t

theorem sphere_dot (t p : ℝ) : inner ℝ (sphereDir 0 0) (sphereDir t p) = cos t := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [sphereDir]

theorem sphere_cont : Continuous (fun z : ℝ × ℝ => sphereDir z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun z : ℝ × ℝ => ![cos z.1,sin z.1*cos z.2,sin z.1*sin z.2])
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp <;> fun_prop

noncomputable def outgoing (u : R3) (t p : ℝ) :=
  refl (‖u‖ • sphereDir 0 0 - u) (‖u‖ • sphereDir t p)

theorem out_sq (u : R3) (t p : ℝ) : ‖outgoing u t p‖^2 = ‖u‖^2 := by
  rw [outgoing,refl_sq,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow,sphere_sq,mul_one]

theorem out_dot (u : R3) (t p : ℝ) :
    inner ℝ u (outgoing u t p) = ‖u‖^2*cos t := by
  have h := refl_dot (‖u‖ • sphereDir 0 0 - u) (‖u‖ • sphereDir 0 0) (‖u‖ • sphereDir t p)
  rw [refl_send _ _ (by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow,sphere_sq,mul_one]),
    real_inner_smul_left,real_inner_smul_right,sphere_dot] at h
  unfold outgoing
  rw [h]
  ring
end P23081
