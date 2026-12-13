import AngularDomination
open MeasureTheory Real Set Filter Topology
open scoped SchwartzMap
namespace P23081

theorem radialGaussianRatio : (∫ r : ℝ in Ioi 0, r^2 * (gaussian r*r^2)) =
    3 * ∫ r : ℝ in Ioi 0, r^2 * gaussian r := by
  have h₄ := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<2)
    (by norm_num : (-1:ℝ)<4) (by norm_num : (0:ℝ)<1/2)
  have h₂ := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<2)
    (by norm_num : (-1:ℝ)<2) (by norm_num : (0:ℝ)<1/2)
  have hp (x:ℝ) : x^(4:ℝ) = x^4 := by norm_cast
  have hq (x:ℝ) : x^(2:ℝ) = x^2 := by norm_cast
  simp only [hp,hq] at h₄ h₂
  have he (x:ℝ) : x^2*(gaussian x*x^2) =
      √(2/π)/(4*π)*(x^4*exp (-(1/2)*x^2)) := by unfold gaussian; ring_nf
  have hm (x:ℝ) : x^2*gaussian x =
      √(2/π)/(4*π)*(x^2*exp (-(1/2)*x^2)) := by unfold gaussian; ring_nf
  simp_rw [he,hm]
  rw [integral_const_mul,integral_const_mul,h₄,h₂,
    show ((4:ℝ)+1)/2 = (2+1)/2+1 by norm_num,
    Gamma_add_one (by norm_num : ((2:ℝ)+1)/2 ≠ 0),
    show -((4:ℝ)+1)/2 = -(2+1)/2-1 by norm_num,
    Real.rpow_sub_one (by norm_num : (1:ℝ)/2 ≠ 0)]
  ring

theorem maxwellEnergy : (∫ x : R3, M x*‖x‖^2) = 3 := by
  have he := integral_fun_norm_addHaar (volume : Measure R3) (fun r => gaussian r*r^2)
  have hm := integral_fun_norm_addHaar (volume : Measure R3) gaussian
  simp only [R3,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat] at he hm
  calc
    _ = 3*(∫ x,M x) := by unfold M R3; rw [he,hm,radialGaussianRatio]; ring
    _ = 3 := by rw [maxwellMass,mul_one]

theorem maxwellMomentum : (∫ u : R3, M u • u) = 0 := by
  let F := fun u : R3 => M u • u
  have ho : (fun u => F (-u)) = fun u => -F u := by
    funext u
    simp [F,M]
  have h := integral_neg_eq_self F volume
  rw [ho,integral_neg] at h
  have hz : (2:ℝ) • (∫ u, F u) = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
end P23081
