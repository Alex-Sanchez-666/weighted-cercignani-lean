import ShellMoves
import MaxwellLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem standard3 : (maxwell (d:=3)) = M := by
  let C := (2*π)^(-(3:ℝ)/2) / (√(2/π)/(4*π))
  have he : (maxwell (d:=3)) = fun x => C * M x := by
    funext x
    simp only [C,maxwell,M,gaussian,Nat.cast_ofNat,neg_div]
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hm := M_mass 3
  rw [he,integral_const_mul,maxwellMass,mul_one] at hm
  simpa only [hm,one_mul] using he

theorem energy_zero (g : R3 → ℝ) :
    energy 0 g = ∫ x, maxwell x * g x^2 := by
  simp [energy,standard3]

theorem shell_ann_le {r : ℝ} (hr : 1 ≤ r) :
    (∫ x : R3, maxwell x * marks r x) ≤ (8*exp 1) * energy 0 (shell plateau r) := by
  have hh := shellMass hr 0
  simp only [abs_zero,Real.rpow_zero,mul_one] at hh
  simpa only [standard3,marks,← indicator_mul_right,← indicator_mul_left,mul_one,
    integral_indicator (annMeas _)] using hh

end P23081.V3

