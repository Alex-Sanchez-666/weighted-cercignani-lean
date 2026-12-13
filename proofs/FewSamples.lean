import TupleLog
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def pooledTuple {s : ℕ} (p : GasTuple s → ℝ) :=
  densityLaw volume (fun x => p x/(∫ z, p z))

structure TupleApproximation {s : ℕ} (f : GasField) (t L η : ℝ) (p : GasTuple s → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  meas : Measurable p
  int : Integrable p
  upper : ∀ᵐ x, p x ≤ L^s
  weightInt : Integrable (fun x => tupleWeight t x*p x)
  moment : (∫ x, tupleWeight t x*p x) ≤ ∫ x : GasTuple s, tupleWeight t x*tupleDensity f t x
  close : (∫ x, |p x-tupleDensity f t x|) ≤ η

noncomputable def fewRate (L D : ℝ) := 2*(1+log L+gasLogConst)*tupleRate tupleBase D

variable {s : ℕ} {T e A B t L D δ θ : ℝ} {h : R3 → ℝ} {f : GasField}
    {p : GasTuple s → ℝ}

theorem fewRatePositive (hl : 1 ≤ L) (hd : 0 ≤ D) : 0 < fewRate L D := by
  have := log_nonneg hl
  have := log_nonneg tupleBaseOne
  have := gasLogConstPos
  unfold fewRate tupleRate
  positivity

theorem smallTupleInformation (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hm : (∫ z, gasSection f t z) = 1) (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ |log δ|) (hl : 1 ≤ L)
    (ha : TupleApproximation f t L (D*δ^θ) p) (hsmall : D*δ^θ ≤ 1/2) :
    let P := pooledTuple p
    let Q := sample (profileLaw (gasSection f t)) s
    1/2 ≤ (∫ z, p z) ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    P ≪ Q ∧ Integrable (logRN P Q) P ∧ infoIntegral P Q ≤ fewRate L D*bridgeScale δ θ := by
  let b := (tupleDensity f t : GasTuple s → ℝ)
  let m := ∫ z, p z
  have hx : WeightedSample volume p b (tupleWeight t) :=
    ⟨ha.nonneg,hw.tuplePositive ht,fun x => le_trans (by exact_mod_cast hs) (tupleWeightLower x t),
      ha.int,hw.tupleInt ht s,tupleMass hm s,ha.weightInt,hw.tupleMoment ht s,ha.moment⟩
  have hc : 1 ≤ 1+log L+gasLogConst := by linarith [log_nonneg hl,gasLogConstPos]
  have hu := hx.normalizedRate (tupleMajorInt s t).1 (hw.tupleTailWeighted ht) tupleBaseOne
    (tupleMajorInt s t).2 hd hq hs' ha.close hsmall hc
    (ha.upper.mono fun x hh => hw.tupleRatio ht hl hh)
  have hn : 0 < m := hu.1
  have hi : ∀ x, 0 ≤ p x/m := fun x => div_nonneg (ha.nonneg x) hn.le
  haveI : IsProbabilityMeasure (densityLaw volume b) :=
    densityProbability (fun z => (hx.bpos z).le) hx.bInt hx.bMass
  have hp : IsProbabilityMeasure (pooledTuple p) :=
    densityProbability hi (ha.int.div_const m) (by rw [integral_div]; exact div_self hn.ne')
  have hj := densityInformation hi hx.bpos (ha.meas.div_const m) (hw.tupleMeas s t) hu.2.1
  rw [hw.tupleLaw ht s]
  exact ⟨hx.massLower (ha.close.trans hsmall),hp,inferInstanceAs (IsProbabilityMeasure (densityLaw volume b)),
    hj.1,hj.2.1,hj.2.2.trans_le hu.2.2⟩
end P23081
