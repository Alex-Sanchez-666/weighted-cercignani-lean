import RawDraw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

variable {P : Measure Cloud} [IsProbabilityMeasure P] {p u : GasTuple s → ℝ}

lemma raw_cap (hd : 0 < δ) (hi : Integrable (sampleWeight δ s) P)
    (hp : OrderedDensity P δ p) (hu : ∀ x, 0 ≤ u x) (hj : Integrable u)
    (he : ordinaryRaw P s = densityLaw volume u) :
    ∀ᵐ x, u x ≤ drawCap δ s*p x := by
  have hc : 0 ≤ drawCap δ s := by unfold drawCap; positivity
  apply ae_le_of_forall_setIntegral_le hj (hp.int.const_mul (drawCap δ s))
  intro E hE _
  have hx := raw_le hd hi hp E
  rw [he,Measure.smul_apply,smul_eq_mul,densityLaw,densityLaw,
    withDensity_apply _ hE,withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal hj.integrableOn (Eventually.of_forall hu),
    ← ofReal_integral_eq_lintegral_ofReal hp.int.integrableOn (Eventually.of_forall hp.nonneg),
    ← ENNReal.ofReal_mul hc] at hx
  rw [integral_const_mul]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg hp.nonneg))).mp hx

lemma raw_normalize (hu : ∀ x, 0 ≤ u x) (hj : Integrable u)
    (he : ordinaryRaw P s = densityLaw volume u) :
    ordinaryLaw P s = pooledTuple u := by
  have he' := drawMeasureMass (P := P) (s := s) (eligibleMeas s) (eligibleNonneg s) (eligibleInt s)
    (fun z => by unfold eligible; split <;> simp)
  have hm := densityEvent hu hj MeasurableSet.univ
  rw [← he,ordinaryRaw,Measure.real,he',ENNReal.toReal_ofReal
    (integral_nonneg (eligibleNonneg s)),Measure.restrict_univ] at hm
  rw [ordinaryLaw,drawNormalized,hm,show drawMeasure P s (eligible s) = _ from he,pooledTuple,
    densityLaw,densityLaw]
  ext E hE
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ hE,withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal hj.integrableOn (Eventually.of_forall hu),
    ← ofReal_integral_eq_lintegral_ofReal (hj.div_const _).integrableOn
      (Eventually.of_forall (fun x => div_nonneg (hu x) (integral_nonneg hu))),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (integral_nonneg hu)),integral_div,div_eq_mul_inv,mul_comm]

end P23081.V3

