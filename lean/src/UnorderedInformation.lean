import UnorderedKL
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

open InformationTheory
variable {P Q μ : Measure Cloud} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem CloudWindow.unorderedInformation (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hs : 2 ≤ |log d|) (hc : PhysicalPower f T d) :
    let R := (initialEnsemble h e d).map (fun z => evolve d z t)
    let Q := poissonCloud (d^2)⁻¹ (profileLaw (gasSection f t))
    let J := klDiv (R.map forgetLabels) (Q.map forgetLabels)
    J ≠ ⊤ ∧ informationCost d R (gasSection f t) = d^2*J.toReal := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  haveI := Measure.isProbabilityMeasure_map (μ := initialEnsemble h e d) (evolveAt d t).aemeasurable
  haveI := poissonProbability (by have := hd.1; positivity : (0:ℝ) < (d^2)⁻¹)
  let g : SamplerProfile := ⟨gasSection f t,hw.mild.sectionMeas t,
    fun _ => hw.mild.nonneg t ht _ _,hw.sectionInt ht,hw.unitMass hp ht⟩
  have h₁ := hw.seriesFirst hp hd.1 ht.1
  have hh := hw.closeFromOne hp hd.1 ht (hc t ht 1 (by push_cast; linarith))
  have hb := hw.pathReadout hp ht hd diameterPowerRange (evolveAt d t)
    ((hw.evolved hp hd.1).mono (fun _ hz => hz t ht.1)) h₁ hh
  have hf := hw.movingKL hp ht hd diameterPowerRange (evolvePreserving hd.1 ht.1)
    (rewindMeas d t) (evolveLeftInverse hd.1 ht.1) h₁ hb (hw.unitMass hp ht)
  haveI : IsProbabilityMeasure (poissonCloud (d^2)⁻¹ (profileLaw (gasSection f t))) := by
    rw [poissonIndependent]
    exact g.cloudProb _
  dsimp only
  have he := hw.unorderedKL hp hd.1 ht.1 g (Measure.AbsolutelyContinuous.rfl (μ := poissonLaw (d^2)⁻¹))
  unfold SamplerProfile.cloud SamplerProfile.law at he
  rw [← poissonIndependent] at he
  rw [he]
  refine ⟨hf,?_⟩
  rw [toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp hf).1 (by simp)]
  rfl

theorem CloudWindow.unorderedSampler (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : 0 ≤ t) (hd : d ∈ Ioc 0 1) (g : SamplerProfile) :
    let R := (initialEnsemble h e d).map (fun z => evolve d z t)
    let G := g.cloud (countLaw (d^2)⁻¹ d)
    klDiv (R.map forgetLabels) (G.map forgetLabels) = klDiv R G := by
  obtain ⟨hπ,_,ha,_⟩ := countCostBound hd
  exact hw.unorderedKL hp hd.1 ht g ha
end P23081
