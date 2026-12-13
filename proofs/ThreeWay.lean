import BestSampler
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {P : Measure Cloud} [IsProbabilityMeasure P] {b u : SamplerProfile} {n d : ℝ}

theorem threeWay (hd : d ∈ Ioc 0 1) (hN : P.map Sigma.fst = countLaw (d^2)⁻¹ d)
    (h : Pooling P u.law n) (hp : ∀ x, 0 < b.val x)
    (hf : klDiv P (poissonCloud (d^2)⁻¹ b.law) ≠ ⊤) (hg : klDiv u.law b.law ≠ ⊤) :
    let A := countLaw (d^2)⁻¹ d
    samplerInf P A ≠ ⊤ ∧
    (∀ g : SamplerProfile, klDiv P (g.cloud A) = samplerInf P A ↔ g.val =ᵐ[volume] u.val) ∧
    informationCost d P b.val =
      d^2*(klDiv A (poissonLaw (d^2)⁻¹)).toReal +
      d^2*n*((samplingCost P A n).toReal + (klDiv u.law b.law).toReal) := by
  let A := countLaw (d^2)⁻¹ d
  haveI : IsProbabilityMeasure A := countProbability (by positivity) d
  haveI := poissonCloudProb (by positivity : 0 ≤ (d^2)⁻¹) b.law
  obtain ⟨hk,he⟩ := countDecomposition hd hN b.law hf
  obtain ⟨hu,hfin,hbest⟩ := bestSampler h hp hk hg
  refine ⟨hfin,hbest,?_⟩
  have hi : infoIntegral P (poissonCloud (d^2)⁻¹ b.law) =
      (klDiv P (poissonCloud (d^2)⁻¹ b.law)).toReal :=
    (toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp hf).1 (by simp)).symm
  have hc := (countKL hd).trans_lt ENNReal.ofReal_lt_top
  have hv := samplerDecomposition h hp hk hg b
  rw [← hu] at hv
  have ht := ENNReal.mul_ne_top (a := ENNReal.ofReal n) ENNReal.ofReal_ne_top hg
  change d^2*infoIntegral P (poissonCloud (d^2)⁻¹ b.law) = d^2*(klDiv A (poissonLaw (d^2)⁻¹)).toReal +
      d^2*n*((samplerInf P A/ENNReal.ofReal n).toReal + (klDiv u.law b.law).toReal)
  rw [hi,he,ENNReal.toReal_add hk hc.ne]
  change d^2*((klDiv P (b.cloud A)).toReal + _) = _
  rw [hv,ENNReal.toReal_add hfin ht,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_ofReal h.pos.le]
  have hn := h.pos
  unfold A
  field_simp
  ring
end P23081
