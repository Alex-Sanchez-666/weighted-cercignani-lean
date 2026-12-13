import InitialBaseline
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ L : ℝ} {f : GasField} {q : GasState → ℝ}

theorem CloudWindow.marginalRate (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hm : (∫ z, gasSection f t z) = 1) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : 1 ≤ |log d|) (hl : 1 ≤ L) (hk : d^θ ≤ 1/2)
    (ha : ReadoutApproximation f t (d^θ) q) (hn : ∀ z, 0 ≤ q z) (hu : ∀ᵐ z, q z ≤ L) :
    Integrable q ∧ 0 < (∫ z, q z) ∧
    klDiv (profileLaw (normalizedOne q)) (profileLaw (gasSection f t)) ≤
      ENNReal.ofReal (fewRate L 1*bridgeScale d θ) := by
  have hi : Integrable q := ha.momentInt.mono' ha.meas.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn z)]
      exact le_mul_of_one_le_left (hn z) (weightOne _ _))
  have hp : ∀ z, 0 < gasSection f t z := fun _ => hw.mild.strictPos hw.time hw.small ht _ _
  have hx : WeightedSample volume q (gasSection f t) (gasWeight t) :=
    ⟨hn,hp,weightOne t,hi,hw.sectionInt ht,hm,ha.momentInt,hw.weightInt ht,ha.moment⟩
  have hb (z) : exp (gasWeight t z/32)*(gasWeight t z/2)*gasSection f t z ≤ tailConst*gasMajor t z := by
    refine le_trans ?_ (hw.tailPoint ht z)
    have hh := weightOne t z
    exact mul_le_mul_of_nonneg_right (mul_le_mul (exp_le_exp.mpr (by linarith))
      (by linarith) (by linarith) (exp_pos _).le) (hp z).le
  have hg : (∫ z, tailConst*gasMajor t z) ≤ 16*tupleBase^(1:ℕ) := by
    rw [integral_const_mul,(gasMajorIntegral t).2,pow_one,tupleBase]
    linarith [mul_nonneg tailConstPos.le majorMassNonneg]
  have hc : 1 ≤ 1+log L+gasLogConst := by linarith [log_nonneg hl,gasLogConstPos]
  have hr : ∀ᵐ z, gasSection f t z < q z → log (q z/gasSection f t z) ≤
      (1+log L+gasLogConst)*gasWeight t z := by
    filter_upwards [hu] with z hz
    intro he
    have hqz := (hp z).trans he
    rw [log_div hqz.ne' (hp z).ne']
    linarith [log_le_log hqz hz,(abs_le.mp (hw.logBound ht z)).1,weightOne t z,
      mul_le_mul_of_nonneg_left (weightOne t z) (log_nonneg hl)]
  obtain ⟨hv,hj,he⟩ := hx.normalizedRate ((gasMajorIntegral t).1.const_mul tailConst) hb tupleBaseOne
    hg hd hq (by simpa using hs) (D := 1) (by simpa using ha.error) (by simpa using hk) hc hr
  haveI : IsProbabilityMeasure (densityLaw volume (gasSection f t)) :=
    densityProbability (fun z => (hp z).le) hx.bInt hm
  have hh (z) : 0 ≤ normalizedOne q z := div_nonneg (hn z) hv.le
  haveI : IsProbabilityMeasure (densityLaw volume (normalizedOne q)) :=
    densityProbability hh (hi.div_const _) (by unfold normalizedOne; rw [integral_div,div_self hv.ne'])
  obtain ⟨hac,hit,heq⟩ := densityInformation hh hp (ha.meas.div_const _) (hw.mild.sectionMeas t) hj
  exact ⟨hi,hv,(infoKL hac hit).trans_le (ENNReal.ofReal_le_ofReal (heq.trans_le he))⟩
end P23081
