import CountLog
open MeasureTheory Real Set Filter
namespace P23081
variable {a d : ℝ}

theorem countLossSum (ha : 1 ≤ a) (hd : 0 ≤ d) :
    Summable (countLoss a d) ∧
    (∑' n, countLoss a d n) ∈ Icc 0
      ((a^2-(a-1/2)*meanN a d)*overlapMass d+(4*thirdN a d+a^3)*pairPenalty d) := by
  have hp := zero_lt_one.trans_le ha
  have hl : HasSum (fun n => probN a d n-poissonProb a n) 0 := by
    simpa only [sub_self] using ((probNSummable hp.le d).hasSum_iff.mpr
      (probNSum hp.le d)).sub (poissonProbSum hp.le)
  have hu := countEnvelopeSum ha hd
  have hi : Summable (countLoss a d) := by
    refine (hu.summable.norm.add hl.summable.norm).of_norm_bounded (fun n => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_le]
    have hh := countLossBounds hp hd n
    constructor <;> linarith [hh.1,hh.2,abs_nonneg (countEnvelope a d n),
      abs_nonneg (probN a d n-poissonProb a n),le_abs_self (countEnvelope a d n),
      neg_le_abs (probN a d n-poissonProb a n)]
  exact ⟨hi,hasSum_le (fun n => (countLossBounds hp hd n).1) hl hi.hasSum,
    hasSum_le (fun n => (countLossBounds hp hd n).2) hi.hasSum hu⟩

noncomputable def countCostConst := 201*excludedCoeff^2+excludedCoeff/2

theorem countScaleBound (hd : d ∈ Ioc 0 1) :
    let a := (d^2)⁻¹
    (a^2-(a-1/2)*meanN a d)*overlapMass d+(4*thirdN a d+a^3)*pairPenalty d ≤ countCostConst := by
  let a := (d^2)⁻¹
  have hp := hd.1
  have ha : 1 ≤ a := one_le_inv₀ (by positivity : 0 < d^2) |>.mpr (by nlinarith [hd.2])
  have hx := zero_le_one.trans ha
  let c := excludedCoeff*d^3
  have hc : 0 ≤ c := mul_nonneg excludedPos.le (by positivity)
  obtain ⟨hm,hn⟩ := meanBounds hx hp.le
  have hu : a^2-(a-1/2)*meanN a d ≤ a^3*c+a/2 := by
    unfold c
    linarith [mul_le_mul_of_nonneg_left hm hx]
  have hh := mul_le_mul hu (overlapBounds hp.le).2 (overlapBounds hp.le).1 (by positivity)
  have hj := mul_le_mul_of_nonneg_right
    (show 4*thirdN a d+a^3 ≤ 25*a^3 by linarith [(thirdBounds ha hp.le).2])
    (show 0 ≤ pairPenalty d by unfold pairPenalty; positivity)
  refine (add_le_add hh hj).trans ?_
  have he : (a^3*c+a/2)*(excludedCoeff*d^3)+25*a^3*pairPenalty d =
      201*excludedCoeff^2+excludedCoeff*d/2 := by
    unfold a c pairPenalty
    field_simp
    <;> ring
  rw [he,countCostConst]
  linarith [mul_le_of_le_one_right excludedPos.le hd.2]

theorem countCostBound (hd : d ∈ Ioc 0 1) :
    let P := countLaw (d^2)⁻¹ d
    let Q := poissonLaw (d^2)⁻¹
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧ Integrable (logRN P Q) P ∧
    infoIntegral P Q ∈ Icc 0 countCostConst := by
  let a := (d^2)⁻¹
  have hp := hd.1
  have ha : 1 ≤ a := (one_le_inv₀ (by positivity : 0 < d^2)).mpr (by nlinarith [hd.2])
  have hx := zero_lt_one.trans_le ha
  haveI : IsProbabilityMeasure (densityLaw Measure.count (poissonProb a)) := poissonProbability hx
  obtain ⟨hs,hu⟩ := countLossSum ha hp.le
  obtain ⟨hi,he⟩ := countIntegral hs
  have hj := densityInformation (probNnonneg a d) (poissonProbPos hx)
    Measurable.of_discrete Measurable.of_discrete hi
  have hh := hj.2.2.trans he
  exact ⟨countProbability hx.le d,poissonProbability hx,hj.1,hj.2.1,
    hu.1.trans_eq hh.symm,hh.trans_le (hu.2.trans (countScaleBound hd))⟩
end P23081
