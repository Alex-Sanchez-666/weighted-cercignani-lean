import ScaleChoice
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}
open Metric
variable {z : ℝ}

noncomputable def riskCoeff := cloudConst * exp (1/8) * (116*sphereFactor^2)

theorem scaleRisk (hz : z ∈ Ioc 0 1) (hc : riskCoeff*z ≤ 1) :
    riskCharge (z^128) (z^48) z⁻¹ ≤ z^20 := by
  have h := hz.1
  have hB := sphereFactorPos
  have hC := cloudConstPos
  have hh : 2*z⁻¹+1 ≤ 3*z⁻¹ := by linarith [(one_le_inv₀ h).mpr hz.2]
  unfold riskCharge riskVolume
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne)
      (ENNReal.mul_ne_top (bandCostFinite _ _) measure_closedBall_lt_top.ne),
    ENNReal.toReal_mul,ENNReal.toReal_mul,radiusVolume (by positivity),radiusVolume (by positivity),
    bandReal (by positivity) (by positivity),radiusVolume (by positivity)]
  calc
    _ ≤ cloudConst * exp (1/8) * (((2*z⁻¹)^3*sphereFactor)*((z^48)^3*sphereFactor) +
        2*(2*z^128)*((3*z⁻¹)^3*sphereFactor)*((z⁻¹)^3*sphereFactor)) := by gcongr
    _ = cloudConst * exp (1/8) * (sphereFactor^2*(8*z^141+108*z^122)) := by field_simp; ring
    _ ≤ cloudConst * exp (1/8) * (sphereFactor^2*(8*z^122+108*z^122)) := by
      have := pow_le_pow_of_le_one h.le hz.2 (by decide : 122 ≤ 141)
      gcongr
    _ = riskCoeff*z*z^121 := by unfold riskCoeff; ring
    _ ≤ 1*z^121 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ z^20 := by rw [one_mul]; exact pow_le_pow_of_le_one h.le hz.2 (by decide)
end P23081
