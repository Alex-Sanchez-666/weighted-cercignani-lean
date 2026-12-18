import QuadTests
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma radial_gauss_exp (n : ℕ) :
    (∫ x : ℝ in Ioi 0, x^n * exp (-(1/2)*x^2)) =
    (1/2:ℝ)^(-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) := by
  simpa only [Real.rpow_natCast,Real.rpow_two] using integral_rpow_mul_exp_neg_mul_rpow
    (p:=2) (q:=(n:ℝ)) (b:=1/2) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num)

lemma radial_gauss_next (n : ℕ) :
    (∫ x : ℝ in Ioi 0, x^(n+2) * exp (-(1/2)*x^2)) =
    ((n:ℝ)+1) * (∫ x : ℝ in Ioi 0, x^n * exp (-(1/2)*x^2)) := by
  rw [radial_gauss_exp,radial_gauss_exp,Nat.cast_add,Nat.cast_ofNat,
    show -((n:ℝ)+2+1)/2 = -((n:ℝ)+1)/2 + (-1) by ring,
    show ((n:ℝ)+2+1)/2 = ((n:ℝ)+1)/2 + 1 by ring,Real.Gamma_add_one (by positivity),
    Real.rpow_add (by norm_num),Real.rpow_neg_one]
  ring

theorem M_energy [NeZero d] : ∫ v : Vel d, ‖v‖^2 * maxwell v = (d:ℝ) := by
  have hd : (d-1:ℕ) + 1 = d := Nat.sub_add_cancel (NeZero.one_le : 1 ≤ d)
  have hh : ((d-1:ℕ):ℝ) + 1 = (d:ℝ) := by exact_mod_cast hd
  let F : ℝ → ℝ := fun x => exp (-(1/2)*x^2)
  have h : (∫ v : Vel d, ‖v‖^2 * F ‖v‖) = (d:ℝ) * ∫ v : Vel d, F ‖v‖ := by
    rw [integral_fun_norm_addHaar volume (fun r => r^2 * F r),integral_fun_norm_addHaar volume F]
    have h' := radial_gauss_next (d-1)
    rw [hh] at h'
    simp only [show Module.finrank ℝ (Vel d) = d by simp [Vel],nsmul_eq_mul,smul_eq_mul,
      ← mul_assoc,← pow_add,F,h']
    ring
  calc
    _ = (2*π)^(-(d:ℝ)/2) * ∫ v : Vel d, ‖v‖^2 * F ‖v‖ := by
      rw [← integral_const_mul]
      simp only [F,maxwell,show ∀ x : ℝ, -x^2/2 = -(1/2)*x^2 by intro x; ring,mul_left_comm]
    _ = (d:ℝ) * ∫ v : Vel d, maxwell v := by
      rw [h,mul_left_comm,← integral_const_mul]
      simp only [F,maxwell,show ∀ x : ℝ, -x^2/2 = -(1/2)*x^2 by intro x; ring]
    _ = _ := by rw [M_mass,mul_one]

end P23081.V3

