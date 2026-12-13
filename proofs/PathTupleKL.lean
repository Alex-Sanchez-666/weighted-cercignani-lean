import ProductMoment
open MeasureTheory Real Set Filter InformationTheory
namespace P23081
variable {h : R3 → ℝ} {T e A B t d L D θ η : ℝ} {f : GasField}
    {F : Cloud → Cloud} {s : ℕ} {p : GasTuple s → ℝ}

theorem CloudWindow.pathTuple (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : 0 < d) (hs : 1 ≤ s)
    (hf : Measurable F) (hr : ∀ᵐ z ∂initialEnsemble h e d, ParticlePath d 0 z t (F z))
    (ho : OrderedDensity ((initialEnsemble h e d).map F) d p) (hm : Measurable p)
    (hu : ∀ᵐ x, p x ≤ L^s) (hc : (∫ x, |p x-tupleDensity f t x|) ≤ η) :
    TupleApproximation f t L η p := by
  obtain _|s := s
  · omega
  have hb := (orderedMoment hd.le hf hr (s+1)).trans (hw.initialTupleMoment hp hd s)
  rw [ho.law,densityLaw,lintegral_withDensity_eq_lintegral_mul volume hm.ennreal_ofReal
    (tupleWeightMeas _ t).ennreal_ofReal,← hw.tupleMomentEq hp ht (s+1)] at hb
  have hn (x : GasTuple (s+1)) := (Nat.cast_nonneg _).trans (tupleWeightLower x t)
  have he : ((fun x => ENNReal.ofReal (p x)) * fun x => ENNReal.ofReal (tupleWeight t x)) =
      fun x => ENNReal.ofReal (tupleWeight t x*p x) := by
    funext x
    rw [Pi.mul_apply,mul_comm (tupleWeight t x),ENNReal.ofReal_mul (ho.nonneg x)]
  rw [he] at hb
  have hh (x) := mul_nonneg (hn x) (ho.nonneg x)
  have hi : Integrable (fun x => tupleWeight t x*p x) := by
    simpa only [ENNReal.toReal_ofReal (hh _)] using
      integrable_toReal_of_lintegral_ne_top ((tupleWeightMeas _ t).mul hm).ennreal_ofReal.aemeasurable
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hh)] at hb
  refine ⟨ho.nonneg,hm,ho.int,hu,hi,?_,hc⟩
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x =>
    mul_nonneg (hn x) (hw.tuplePositive ht x).le)).mp hb

theorem CloudWindow.pathTupleKL (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ |log d|) (hl : 1 ≤ L)
    (hf : Measurable F) (hr : ∀ᵐ z ∂initialEnsemble h e d, ParticlePath d 0 z t (F z))
    (ho : OrderedDensity ((initialEnsemble h e d).map F) d p) (hm : Measurable p)
    (hu : ∀ᵐ x, p x ≤ L^s) (hc : (∫ x, |p x-tupleDensity f t x|) ≤ D*d^θ)
    (hsmall : D*d^θ ≤ 1/2) :
    klDiv (pooledTuple p) (sample (profileLaw (gasSection f t)) s) ≤
      ENNReal.ofReal (fewRate L D*bridgeScale d θ) :=
  smallTupleKL hw ht (hw.unitMass hp ht) hd hq hs hs' hl
    (hw.pathTuple hp ht hd.1 hs hf hr ho hm hu hc) hsmall
end P23081
