import PhysicalGap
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

noncomputable def sphereFactor := π*4/3

theorem sphereFactorPos : 0 < sphereFactor := by unfold sphereFactor; positivity

theorem radiusVolume {r : ℝ} (hr : 0 ≤ r) :
    (volume (closedBall (0:R3) r)).toReal = r^3*sphereFactor := by
  rw [EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem bandReal (hr : 0 ≤ R) (he : 0 ≤ η) :
    (bandCost R η).toReal = 2*η*((R+1)^3*sphereFactor) := by
  rw [bandCost,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),radiusVolume (by positivity)]

theorem bandCostFinite (R η : ℝ) : bandCost R η ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne

theorem branchFinite (R η ρ : ℝ) : branchCost R η ρ ≠ ⊤ := by
  unfold branchCost
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨bandCostFinite _ _, bandCostFinite _ _⟩) (measure_ne_top _ _), ENNReal.mul_ne_top measure_closedBall_lt_top.ne (bandCostFinite _ _)⟩

theorem branchReal (hr : 0 ≤ R) (he : 0 ≤ η) (hp : 0 < ρ) :
    (branchCost R η ρ).toReal = ((bandCost R η).toReal + (bandCost R (η/ρ)).toReal) *
      surface.real univ + (R^3*sphereFactor)*(108*ρ*sphereFactor) := by
  unfold branchCost
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨bandCostFinite _ _,bandCostFinite _ _⟩) (measure_ne_top _ _))
      (ENNReal.mul_ne_top measure_closedBall_lt_top.ne (bandCostFinite _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add (bandCostFinite _ _) (bandCostFinite _ _),
    radiusVolume hr,bandReal (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 2*ρ),Measure.real]
  ring

theorem scaledBand (hz : z ∈ Ioc 0 1) (he : 0 ≤ η) (hle : η ≤ z^24) :
    (bandCost z⁻¹ η).toReal ≤ 16*sphereFactor*z^21 := by
  have h := hz.1
  have hh : z⁻¹+1 ≤ 2*z⁻¹ := by linarith [one_le_inv₀ h |>.mpr hz.2]
  rw [bandReal (by positivity) he]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hle (by norm_num))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 3) sphereFactorPos.le)
      (mul_nonneg (by positivity) sphereFactorPos.le) (by positivity)).trans_eq ?_
  field_simp
  <;> ring
end P23081
