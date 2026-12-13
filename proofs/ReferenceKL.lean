import MathlibKL
open MeasureTheory InformationTheory Set Filter Real
namespace P23081
variable {X : Type*} [MeasurableSpace X] {P Q R : Measure X}

theorem changeAC {w : X → ENNReal} (hm : Measurable w) (ha : P ≪ Q) :
    P ≪ Q.withDensity w ↔ ∀ᵐ x ∂P, w x ≠ 0 := by
  constructor
  · intro h
    exact h.ae_le ((ae_withDensity_iff hm).mpr (Eventually.of_forall fun _ h => h))
  · intro h E hE
    have hh : ∀ᵐ x ∂Q.withDensity w, x ∉ E := by simpa [ae_iff] using hE
    have ht := ha.ae_le ((ae_withDensity_iff hm).mp hh)
    suffices hh : ∀ᵐ x ∂P, x ∉ E by simpa [ae_iff] using hh
    filter_upwards [ht,h] with x hx h1
    exact hx h1

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

theorem llrChain (ha : P ≪ R) (hb : R ≪ Q) :
    llr P Q =ᵐ[P] fun x => llr P R x + llr R Q x := by
  have hc := ha.trans hb
  filter_upwards [hc.ae_eq (Measure.rnDeriv_mul_rnDeriv ha (κ := Q)),Measure.rnDeriv_pos ha,
    ha.ae_le (Measure.rnDeriv_pos hb),ha.ae_le (Measure.rnDeriv_lt_top P R),
    hc.ae_le (Measure.rnDeriv_lt_top R Q)] with x he hx hy hz ht
  unfold llr
  rw [← he,Pi.mul_apply,ENNReal.toReal_mul,log_mul (ENNReal.toReal_pos hx.ne' hz.ne).ne'
    (ENNReal.toReal_pos hy.ne' ht.ne).ne']

theorem changeFinite (ha : P ≪ R) (hb : R ≪ Q) (hf : klDiv P Q ≠ ⊤) :
    klDiv P R ≠ ⊤ ↔ Integrable (llr R Q) P := by
  have hi := (klDiv_ne_top_iff.mp hf).2
  have he := llrChain ha hb
  constructor
  · intro h
    apply (hi.sub (klDiv_ne_top_iff.mp h).2).congr
    filter_upwards [he] with x hx
    simp [hx]
  · intro h
    refine klDiv_ne_top_iff.mpr ⟨ha,(hi.sub h).congr ?_⟩
    filter_upwards [he] with x hx
    simp [hx]

theorem changeKL (ha : P ≪ R) (hb : R ≪ Q) (hf : klDiv P Q ≠ ⊤)
    (hi : Integrable (llr R Q) P) :
    (klDiv P Q).toReal = (klDiv P R).toReal + ∫ x, llr R Q x ∂P := by
  have hj := (klDiv_ne_top_iff.mp ((changeFinite ha hb hf).mpr hi)).2
  rw [toReal_klDiv_of_measure_eq (ha.trans hb) (by simp),toReal_klDiv_of_measure_eq ha (by simp),
    integral_congr_ae (llrChain ha hb),integral_add hj hi]
end P23081
