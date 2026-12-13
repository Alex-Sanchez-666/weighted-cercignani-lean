import CountCost
open MeasureTheory Real Set Filter Metric
namespace P23081

noncomputable def sectorHit (a d : ℝ) (y : R3) (n : ℕ) :=
  (accept a d).toReal⁻¹ * poissonProb a n * hitProb d d y n
noncomputable def insertionChance (a d : ℝ) (y : R3) := 1 - ∑' n, sectorHit a d y n

theorem sectorHitNonneg (a d : ℝ) (y : R3) (n : ℕ) : 0 ≤ sectorHit a d y n :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    measureReal_nonneg

theorem sectorHitBound {a : ℝ} (ha : 0 < a) (d : ℝ) (y : R3) (n : ℕ) :
    sectorHit a d y (n+1) ≤ (a*maxwellLaw.real (closedBall y d))*probN a d n := by
  have hp : poissonProb a (n+1)*(n+1:ℝ) = a*poissonProb a n := by
    unfold poissonProb poissonWeight
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    field_simp
  have he : probN a d n = (accept a d).toReal⁻¹ * poissonProb a n * available d n := by
    simp only [probN,Measure.real,hardCenters,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,freeCenters,ENNReal.toReal_mul,ENNReal.toReal_inv,available,
      poissonProb,mul_assoc]
  rw [sectorHit,he]
  refine (mul_le_mul_of_nonneg_left (hitUpper d d y n)
    (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (poissonProbPos ha _).le)).trans_eq ?_
  linarith [congrArg (fun r => (accept a d).toReal⁻¹*r*maxwellLaw.real (closedBall y d)*available d n) hp]

theorem insertionBounds {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (y : R3) :
    insertionChance a d y ∈ Icc (1-a*(excludedCoeff*d^3)) 1 := by
  have hu := (probNSummable ha.le d).mul_left (a*maxwellLaw.real (closedBall y d))
  have hi := Summable.of_nonneg_of_le (fun n => sectorHitNonneg a d y (n+1))
    (sectorHitBound ha d y) hu
  have hh := hi.tsum_le_tsum (sectorHitBound ha d y) hu
  rw [tsum_mul_left,probNSum ha.le,mul_one] at hh
  have hs : Summable (sectorHit a d y) := (summable_nat_add_iff 1).mp hi
  have he : sectorHit a d y 0 = 0 := by rw [sectorHit,hitZero,mul_zero]
  unfold insertionChance
  constructor
  · apply sub_le_sub_left
    rw [hs.tsum_eq_zero_add,he,zero_add]
    exact hh.trans (mul_le_mul_of_nonneg_left (maxwellBall hd y) ha.le)
  exact sub_le_self _ (tsum_nonneg (sectorHitNonneg a d y))

theorem scaledInsertion {d : ℝ} (hd : 0 < d) (y : R3) :
    insertionChance (d^2)⁻¹ d y ∈ Icc (1-excludedCoeff*d) 1 := by
  have hh := insertionBounds (show 0 < (d^2)⁻¹ by positivity) hd.le y
  rwa [show (d^2)⁻¹*(excludedCoeff*d^3) = excludedCoeff*d by field_simp] at hh
theorem sectorHitSum {a : ℝ} (ha : 0 < a) (d : ℝ) (y : R3) :
    Summable (sectorHit a d y) := by
  have hu := (probNSummable ha.le d).mul_left (a*maxwellLaw.real (closedBall y d))
  exact (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
    (fun n => sectorHitNonneg a d y (n+1)) (sectorHitBound ha d y) hu)

theorem insertionMeas {a : ℝ} (ha : 0 < a) (d : ℝ) : Measurable (insertionChance a d) := by
  unfold insertionChance
  apply measurable_const.sub
  refine measurable_of_tendsto_metrizable
    (f := fun s : ℕ => fun y => ∑ n ∈ Finset.range s, sectorHit a d y n) ?_ ?_
  · exact fun s => Finset.measurable_sum (Finset.range s) fun n _ => measurable_const.mul (hitProbMeas d n)
  exact tendsto_pi_nhds.mpr fun y => (sectorHitSum ha d y).hasSum.tendsto_sum_nat
end P23081
