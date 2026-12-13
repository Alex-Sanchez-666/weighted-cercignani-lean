import OrderedDensity
open MeasureTheory Real Set Filter
namespace P23081

theorem ordinaryBound {d θ D : ℝ} (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hk : d ≤ 1/4) {s : ℕ} (hs : (s:ℝ) ≤ |log d|) (Q : Measure R3) [IsProbabilityMeasure Q]
    {F : Cloud → Cloud} (hf : Measurable F) (hn : ∀ᵐ z ∂initialLaw d Q, (F z).1 = z.1)
    {u q : GasState → ℝ} {p : GasTuple s → ℝ}
    (hu : ∀ z, 0 ≤ u z) (hi : Integrable u) (hm : (∫ z, u z) = 1)
    (hp : OrderedDensity ((initialLaw d Q).map F) d p)
    (he : (∫ x, |p x-iidDensity u x|) ≤ D*d^θ)
    (hg : ∀ z, 0 ≤ q z) (hj : Integrable q) (ha : (∫ z, |q z-u z|) ≤ D*d^θ)
    (hsmall : D*d^θ ≤ 1/2) :
    let P := (initialLaw d Q).map F
    IsProbabilityMeasure (ordinaryLaw P s) ∧
    IsProbabilityMeasure (sample (profileLaw (normalizedOne q)) s) ∧
    ∀ E : Set (GasTuple s), MeasurableSet E →
      |(ordinaryLaw P s).real E - (sample (profileLaw (normalizedOne q)) s).real E| ≤
        4*√(8+2*D)*d^(θ/2) + (2*(D*d^θ)+s*(2*(D*d^θ))) := by
  haveI : IsProbabilityMeasure ((initialLaw d Q).map F) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨hw,ht⟩ := sampleWeightTransport hd.1 Q hf hn s
  have ho := hp.mass hw
  have hb := densityMassError hp.int (iidInt hi s) (by rw [iidMass,hm,one_pow]) he
  have hl : 1-D*d^θ ≤ ∫ z, tupleCount d s z.1 ∂initialLaw d Q := by
    rw [← ht,ho]
    linarith [(abs_le.mp hb).1]
  have hx : 0 < ∫ z, q z := by linarith [(abs_le.mp (densityMassError hj hi hm ha)).1]
  haveI : IsProbabilityMeasure (profileLaw (normalizedOne q)) :=
    densityProbability (fun x => div_nonneg (hg x) hx.le) (hj.div_const _)
      (by unfold normalizedOne; rw [integral_div,div_self hx.ne'])
  refine ⟨ordinaryProb hw (by rw [ho]; linarith [(abs_le.mp hb).1]),inferInstance,?_⟩
  intro E hE
  have hcmp := ordinarySelection hd hq hk hs Q hl hf hn
    (K := drawEvent E) (drawEventMeas hE).ennreal_toReal (drawBounds E)
  have hvar := pooledVariation hu hi hm hp.nonneg hp.int he hg hj ha hsmall hE
  apply (abs_sub_le _ ((pooledTuple p).real E) _).trans
  refine add_le_add ?_ hvar
  rw [ordinaryLaw,drawNormalizedApply (eligibleMeas s) (eligibleNonneg s) (eligibleInt s) hE,
    ← hp.selectedEvent hw hE]
  exact hcmp
end P23081
