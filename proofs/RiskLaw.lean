import PairRisk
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

theorem tiltOnePos (a t : ℝ) (z : GasState) : 0 < tiltOne a t z :=
  mul_pos (freePositive _ _ _) (exp_pos _)

theorem tiltOneCeiling (ha : a ≤ 1/8) (t : ℝ) (z : GasState) :
    tiltOne a t z ≤ cloudConst * exp (1/8) := by
  unfold tiltOne gasSection gasWeight
  rw [cloudFormula,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ cloudConstPos.le
  exact exp_le_exp.mpr (by linarith [cloudYNonneg t z.1 z.2,
    mul_le_mul_of_nonneg_right ha (cloudYNonneg t z.1 z.2)])

theorem tiltSample (ha : a ∈ Icc 0 (1/8:ℝ)) (t : ℝ) (s : ℕ) :
    sample (profileLaw (tiltOne a t)) s = densityLaw volume (tiltTuple a t : GasTuple s → ℝ) := by
  rw [profileSample (tiltOnePos a t) (tiltOneInt ha t).1]
  simp_rw [expRatio (tiltOnePos a t),← tiltProd]
  rfl

theorem tiltFinite (ha : a ∈ Icc 0 (1/8:ℝ)) (t : ℝ) :
    IsFiniteMeasure (profileLaw (tiltOne a t)) := by
  constructor
  rw [profileLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tiltOneInt ha t).1 (Eventually.of_forall fun z => (tiltOnePos a t z).le)]
  exact ENNReal.ofReal_lt_top

theorem tiltTotal (ha : a ∈ Icc 0 (1/8:ℝ)) (t : ℝ) (s : ℕ) :
    sample (profileLaw (tiltOne a t)) s univ ≤ ENNReal.ofReal (exp (s*(a*tiltCost))) := by
  rw [tiltSample ha,densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tiltIntegralBound ha t s).1
      (Eventually.of_forall fun z => (tiltPos a t z).le)]
  exact ENNReal.ofReal_le_ofReal (tiltIntegralBound ha t s).2

noncomputable def riskCharge (d η R : ℝ) := cloudConst * exp (1/8) * (riskVolume d η R).toReal

theorem riskChargePos (d η R : ℝ) : 0 ≤ riskCharge d η R :=
  mul_nonneg (mul_nonneg cloudConstPos.le (exp_pos _).le) ENNReal.toReal_nonneg

theorem riskOne (ha : a ≤ 1/8) (t d η R : ℝ) (z : GasState) :
    profileLaw (tiltOne a t) (pairRisk d η R z) ≤ ENNReal.ofReal (riskCharge d η R) := by
  have hm : MeasurableSet (pairRisk d η R z) :=
    pairRiskMeas (p := id) (z := fun _ => z) measurable_id measurable_const _ _ _
  rw [profileLaw,withDensity_apply _ hm,riskCharge,
      ENNReal.ofReal_mul (mul_nonneg cloudConstPos.le (exp_pos _).le),
      ENNReal.ofReal_toReal (riskVolumeFinite _ _ _)]
  refine le_trans (lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (tiltOneCeiling ha t p))) ?_
  rw [setLIntegral_const]
  exact mul_le_mul_left' (pairRiskVolume d η R z) _
end P23081
