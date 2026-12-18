import RemoveExclusion
open MeasureTheory Real Set Filter InformationTheory
namespace P23081
variable {h : R3 → ℝ} {T e A B t d L θ : ℝ} {f : GasField}
    {F : Cloud → Cloud} {s : ℕ} {p : GasTuple s → ℝ} {q : GasState → ℝ}

theorem CloudWindow.restrictedKL (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ |log d|) (hl : 1 ≤ L)
    (hf : Measurable F) (hr : ∀ᵐ z ∂initialEnsemble h e d, ParticlePath d 0 z t (F z))
    (ho : OrderedDensity ((initialEnsemble h e d).map F) d p) (hm : Measurable p)
    (hu : ∀ᵐ x, p x ≤ L^s) (hc : (∫ x, |p x-restrictedProduct f t d x|) ≤ d^θ)
    (hsmall : exclusionFactor*d^θ ≤ 1/2) :
    klDiv (pooledTuple p) (sample (profileLaw (gasSection f t)) s) ≤
      ENNReal.ofReal (fewRate L exclusionFactor*bridgeScale d θ) :=
  hw.pathTupleKL hp ht hd hq hs hs' hl hf hr ho hm hu
    (hw.tupleError hp ht hd hq hs' ho.int hc) hsmall

theorem CloudWindow.restrictedTV (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hk : d ≤ 1/4) (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ |log d|)
    (hf : Measurable F) (hr : ∀ᵐ z ∂initialEnsemble h e d, ParticlePath d 0 z t (F z))
    (ho : OrderedDensity ((initialEnsemble h e d).map F) d p)
    (hc : (∫ x, |p x-restrictedProduct f t d x|) ≤ d^θ)
    (hn : ∀ z, 0 ≤ q z) (hi : Integrable q) (ha : (∫ z, |q z-gasSection f t z|) ≤ d^θ)
    (hsmall : exclusionFactor*d^θ ≤ 1/2) :
    let P := (initialEnsemble h e d).map F
    IsProbabilityMeasure (ordinaryLaw P s) ∧
    IsProbabilityMeasure (sample (profileLaw (normalizedOne q)) s) ∧
    eventTV (ordinaryLaw P s) (sample (profileLaw (normalizedOne q)) s) ≤
      ordinaryRate exclusionFactor*(d^(θ/2)+s*d^θ) := by
  haveI := hw.prepared hp
  have hu (z : GasState) : 0 ≤ gasSection f t z := hw.mild.nonneg t ht _ _
  have he : 1 ≤ exclusionFactor := by unfold exclusionFactor; linarith [ballCapNonneg]
  exact ordinaryTV hd hq hk hs hs' (preparation (perturb h e)) hf
    (hr.mono fun _ hz => hz.countEq) hu (hw.sectionInt ht) (hw.unitMass hp ht) ho
    (hw.tupleError hp ht hd hq hs' ho.int hc) hn hi
    (ha.trans (le_mul_of_one_le_left (rpow_nonneg hd.1.le _) he)) hsmall
end P23081
