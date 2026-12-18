import CountReference
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def countLoss (a d : ℝ) (n : ℕ) :=
  probN a d n*log (probN a d n/poissonProb a n)
noncomputable def countEnvelope (a d : ℝ) (n : ℕ) :=
  probN a d n*((a^2-(a-1/2)*n)*overlapMass d + (4*(n:ℝ)^3+a^3)*pairPenalty d)

variable {a d : ℝ}
theorem countRatio (ha : 0 < a) (d : ℝ) (n : ℕ) :
    probN a d n/poissonProb a n = available d n/(accept a d).toReal := by
  have he : probN a d n = (accept a d).toReal⁻¹ * poissonProb a n * available d n := by
    simp only [probN,Measure.real,hardCenters,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,freeCenters,ENNReal.toReal_mul,ENNReal.toReal_inv,available,
      poissonProb,mul_assoc]
  rw [he]
  have := poissonProbPos ha n
  field_simp

theorem countLossBounds (ha : 0 < a) (hd : 0 ≤ d) (n : ℕ) :
    countLoss a d n ∈ Icc (probN a d n-poissonProb a n) (countEnvelope a d n) := by
  refine ⟨sub_nonneg.mp (gapNonneg (probNnonneg _ _ _) (poissonProbPos ha n)),?_⟩
  rcases (probNnonneg a d n).eq_or_lt with hz|hp
  · simp [countLoss,countEnvelope,← hz]
  have hv : 0 < (accept a d).toReal :=
    ENNReal.toReal_pos (acceptBounds ha.le d).1.ne' ((acceptBounds ha.le d).2.trans_lt ENNReal.one_lt_top).ne
  have hu : 0 < available d n := by
    have hx := div_pos hp (poissonProbPos ha n)
    rw [countRatio ha] at hx
    exact (div_pos_iff_of_pos_right hv).mp hx
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [countRatio ha,log_div hu.ne' hv.ne']
  have hh := availableLog hd hu
  unfold logAvailableBound at hh
  have ht := (abs_le.mp (clusterEstimate ha hd)).2
  linarith [mul_nonneg (sq_nonneg (a-(n:ℝ))) (overlapBounds hd).1]

theorem countEnvelopeSum (ha : 1 ≤ a) (hd : 0 ≤ d) :
    HasSum (countEnvelope a d)
      ((a^2-(a-1/2)*meanN a d)*overlapMass d+(4*thirdN a d+a^3)*pairPenalty d) := by
  have hp := zero_le_one.trans ha
  have h0 : HasSum (probN a d) 1 := (probNSummable hp d).hasSum_iff.mpr (probNSum hp d)
  have h1 : HasSum (fun n => probN a d n*(n:ℝ)) (meanN a d) := (firstSum hp hd).hasSum
  have h3 : HasSum (fun n => probN a d n*(n:ℝ)^3) (thirdN a d) := (thirdBounds ha hd).1.hasSum
  have hu := (((h0.mul_left (a^2)).sub (h1.mul_left (a-1/2))).mul_right (overlapMass d)).add
    (((h3.mul_left 4).add (h0.mul_left (a^3))).mul_right (pairPenalty d))
  simp only [mul_one] at hu
  refine hu.congr_fun (fun n => ?_)
  unfold countEnvelope
  ring
end P23081
