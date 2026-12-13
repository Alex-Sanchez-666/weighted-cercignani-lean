import IndependentCloud
open MeasureTheory InformationTheory Set Filter Real
namespace P23081

theorem countDecomposition {d : ℝ} (hd : d ∈ Ioc 0 1) {P : Measure Cloud} [IsProbabilityMeasure P]
    (hN : P.map Sigma.fst = countLaw (d^2)⁻¹ d)
    (U : Measure GasState) [IsProbabilityMeasure U]
    (hf : klDiv P (poissonCloud (d^2)⁻¹ U) ≠ ⊤) :
    let R := independentCloud (countLaw (d^2)⁻¹ d) U
    klDiv P R ≠ ⊤ ∧ klDiv P (poissonCloud (d^2)⁻¹ U) =
      klDiv P R + klDiv (countLaw (d^2)⁻¹ d) (poissonLaw (d^2)⁻¹) := by
  obtain ⟨hA,hB,ha,hi,_⟩ := countCostBound hd
  haveI := independentProb (countLaw (d^2)⁻¹ d) U
  haveI := poissonCloudProb (by positivity : 0 ≤ (d^2)⁻¹) U
  exact projectionKL sectorCountMeas hN (by rw [poissonIndependent]; exact independentCountChange ha U)
    hf (klDiv_ne_top_iff.mpr ⟨ha,hi⟩)

theorem mappedCountLaw {d : ℝ} (Q : Measure R3) [IsProbabilityMeasure Q]
    {F : Cloud → Cloud} (hf : Measurable F) (hn : ∀ᵐ z ∂initialLaw d Q, (F z).1 = z.1) :
    ((initialLaw d Q).map F).map Sigma.fst = countLaw (d^2)⁻¹ d := by
  rw [Measure.map_map sectorCountMeas hf,Measure.map_congr (show Sigma.fst ∘ F =ᵐ[initialLaw d Q]
    Sigma.fst from hn)]
  exact countProjection Q (by positivity) d
end P23081
