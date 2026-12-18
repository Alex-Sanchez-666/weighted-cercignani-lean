import SectorIntegral
import Invariant
open MeasureTheory Real Set Filter
namespace P23081

theorem maxwellInt : Integrable M := by simpa using weightInt 0

theorem maxwellMass : (∫ x, M x) = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R3)
    (show (0:ℝ) < 1/2 by norm_num)
  have he (x : R3) : M x = √(2/π)/(4*π) * exp (-(1/2) * ‖x‖^2) := by
    unfold M gaussian
    ring_nf
  simp_rw [he]
  rw [integral_const_mul,h]
  simp only [R3,finrank_euclideanSpace_fin,Nat.cast_ofNat]
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  have ht : √(2/π) * √(π/(1/2)) = 2 := by
    rw [← Real.sqrt_mul (by positivity),show 2/π*(π/(1/2)) = 4 by field_simp; ring]
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hp := Real.pi_pos
  rw [show π/(1/2) = 2*π by ring] at ht
  field_simp
  nlinarith

noncomputable def maxwellLaw : Measure R3 := volume.withDensity (fun x => ENNReal.ofReal (M x))

instance maxwellProb : IsProbabilityMeasure maxwellLaw := by
  constructor
  rw [maxwellLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal maxwellInt (Eventually.of_forall fun x => (Mpos x).le),
    maxwellMass,ENNReal.ofReal_one]

theorem maxwellExpectation (g : R3 → ℝ) :
    (∫ x, g x ∂maxwellLaw) = ∫ x, M x * g x := by
  unfold maxwellLaw
  have hm : Measurable M := by unfold M gaussian; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Mpos _).le,smul_eq_mul]
end P23081
