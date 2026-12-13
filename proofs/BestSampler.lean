import SamplerProfile
open MeasureTheory InformationTheory Real Set Filter
namespace P23081

noncomputable def samplerInf (P : Measure Cloud) (A : Measure ℕ) :=
  ⨅ g : SamplerProfile, klDiv P (g.cloud A)

noncomputable def samplingCost (P : Measure Cloud) (A : Measure ℕ) (n : ℝ) :=
  samplerInf P A / ENNReal.ofReal n

variable {A : Measure ℕ} [IsProbabilityMeasure A] {P : Measure Cloud} [IsProbabilityMeasure P]
    {b u : SamplerProfile} {n : ℝ}

theorem samplerDecomposition (h : Pooling P u.law n) (hp : ∀ x, 0 < b.val x)
    (hf : klDiv P (b.cloud A) ≠ ⊤) (hg : klDiv u.law b.law ≠ ⊤) (g : SamplerProfile) :
    klDiv P (g.cloud A) = klDiv P (u.cloud A) + ENNReal.ofReal n * klDiv u.law g.law := by
  obtain ⟨hu,he⟩ := SamplerProfile.difference u h hp hf hg (by simp)
  by_cases ht : klDiv u.law g.law ≠ ⊤
  · obtain ⟨hi,hj⟩ := SamplerProfile.difference g h hp hf hg ht
    have hk := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht (a := ENNReal.ofReal n)
    apply (ENNReal.toReal_eq_toReal hi (ENNReal.add_ne_top.mpr ⟨hu,hk⟩)).mp
    rw [ENNReal.toReal_add hu hk,ENNReal.toReal_mul,ENNReal.toReal_ofReal h.pos.le]
    rw [klDiv_self,ENNReal.toReal_zero] at he
    linarith
  · have hh := mt (SamplerProfile.finite g h hp hf hg).mp ht
    rw [not_ne_iff.mp hh,not_ne_iff.mp ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr h.pos).ne',add_top]

theorem samplerLawEq (g k : SamplerProfile) : g.law = k.law ↔ g.val =ᵐ[volume] k.val := by
  constructor
  · intro he
    have hh : g.law.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (g.val x) :=
      Measure.rnDeriv_withDensity _ g.meas.ennreal_ofReal
    have ht : k.law.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (k.val x) :=
      Measure.rnDeriv_withDensity _ k.meas.ennreal_ofReal
    rw [he] at hh
    filter_upwards [hh.symm.trans ht] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (g.nonneg x) (k.nonneg x)).mp hx
  · intro he
    exact withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx)

theorem bestSampler (h : Pooling P u.law n) (hp : ∀ x, 0 < b.val x)
    (hf : klDiv P (b.cloud A) ≠ ⊤) (hg : klDiv u.law b.law ≠ ⊤) :
    samplerInf P A = klDiv P (u.cloud A) ∧ samplerInf P A ≠ ⊤ ∧
    ∀ g : SamplerProfile, klDiv P (g.cloud A) = samplerInf P A ↔ g.val =ᵐ[volume] u.val := by
  have hu := (SamplerProfile.difference u h hp hf hg (by simp)).1
  have he : samplerInf P A = klDiv P (u.cloud A) := by
    apply le_antisymm (iInf_le (fun g : SamplerProfile => klDiv P (g.cloud A)) u)
    apply le_iInf
    intro g
    rw [samplerDecomposition h hp hf hg g]
    exact le_self_add
  refine ⟨he,he.trans_ne hu,?_⟩
  intro g
  rw [he,samplerDecomposition h hp hf hg g,← samplerLawEq,eq_comm (a := g.law),
    ← klDiv_eq_zero_iff]
  constructor
  · intro hh
    have hz := (ENNReal.add_right_inj hu).mp (hh.trans (add_zero _).symm)
    exact (mul_eq_zero.mp hz).resolve_left (ENNReal.ofReal_pos.mpr h.pos).ne'
  · intro hh
    rw [hh,mul_zero,add_zero]
end P23081
