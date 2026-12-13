import Rejection
open MeasureTheory Real Set Metric Filter
namespace P23081
theorem ballProbInt (d : ℝ) :
    Integrable (fun y => maxwellLaw.real (closedBall y d)) maxwellLaw := by
  let S := {z : R3 × R3 | dist z.2 z.1 ≤ d}
  have hs : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hm : Measurable (fun y => maxwellLaw.real (closedBall y d)) :=
    (measurable_measure_prodMk_left (ν := maxwellLaw) hs).ennreal_toReal
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem hitZero (d r : ℝ) (y : R3) : hitProb d r y 0 = 0 := by
  simp [hitProb,hit]

theorem rejectionZero (d : ℝ) : available d 0 - available d 1 = 0 := by
  rw [rejectedMass d 0]
  simp [hitZero]

noncomputable def pairPenalty (d : ℝ) := 8*(excludedCoeff*d^3)^2

theorem hitPenalty {d : ℝ} (hd : 0 ≤ d) (y : R3) (n : ℕ) :
    maxwellLaw.real (closedBall y d)*hitProb d (2*d) y n ≤
    n*pairPenalty d*available d (n-1) := by
  cases n with
  | zero => simp [hitZero]
  | succ k =>
    have hi := hitUpper d (2*d) y k
    have hj := maxwellBall (by positivity : 0 ≤ 2*d) y
    have ha : 0 ≤ available d k := measureReal_nonneg
    have hb : 0 ≤ hitProb d (2*d) y (k+1) := measureReal_nonneg
    have hc := hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj
      (show (0:ℝ) ≤ k+1 by positivity)) ha)
    have hh := excludedPos
    refine (mul_le_mul (maxwellBall hd y) hc hb (by positivity)).trans_eq ?_
    simp only [Nat.succ_sub_one,Nat.cast_succ,pairPenalty]
    ring

theorem rejectionRate {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    let L := (n+1:ℝ)*overlapMass d*available d n
    let P := (n+1:ℝ)*n*pairPenalty d*available d (n-1)
    available d (n+1) - available d (n+2) ∈ Icc (L-P) L := by
  let C := (n+1:ℝ)*n*pairPenalty d*available d (n-1)
  let F := fun y => (n+1:ℝ)*maxwellLaw.real (closedBall y d)*available d n
  have hf : Integrable F maxwellLaw := ((ballProbInt d).const_mul _).mul_const _
  have he : (∫ y, F y ∂maxwellLaw) = (n+1:ℝ)*overlapMass d*available d n := by
    unfold F overlapMass
    rw [integral_mul_const,integral_const_mul]
  dsimp only
  rw [rejectedMass,← he]
  constructor
  · have hl (y : R3) : F y-C ≤ hitProb d d y (n+1) := by
      refine le_trans ?_ (hitLower hd y n)
      unfold F C
      linarith [mul_le_mul_of_nonneg_left (hitPenalty hd y n) (show (0:ℝ) ≤ n+1 by positivity)]
    have hu := integral_mono (hf.sub (integrable_const C)) (hitProbInt d (n+1)) hl
    rw [integral_sub' hf (integrable_const C),integral_const,measureReal_univ_eq_one,one_smul] at hu
    exact hu
  exact integral_mono (hitProbInt d (n+1)) hf (fun y => hitUpper d d y n)
end P23081
