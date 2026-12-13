import SufficientKL
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

open InformationTheory
variable {P Q μ : Measure Cloud} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem cloudProductSnapshot (g : GasState → ℝ) (z : Cloud) :
    ((forgetLabels z).particles.map g).prod = cloudProduct g z := by
  simp only [forgetLabels,Multiset.map_map,cloudProduct,Finset.prod_eq_multiset_prod]
  rfl

theorem CloudWindow.unorderedKL (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) (g : SamplerProfile) {π₀ : Measure ℕ} [IsProbabilityMeasure π₀]
    (ha : π₀ ≪ poissonLaw (d^2)⁻¹) :
    let R := (initialEnsemble h e d).map (fun z => evolve d z t)
    klDiv (R.map forgetLabels) ((g.cloud π₀).map forgetLabels) = klDiv R (g.cloud π₀) := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  haveI := Measure.isProbabilityMeasure_map (μ := initialEnsemble h e d) (evolveAt d t).aemeasurable
  haveI := poissonProbability (by positivity : (0:ℝ) < (d^2)⁻¹)
  let a : Cloud → ENNReal := π₀.rnDeriv (poissonLaw (d^2)⁻¹) ∘ Sigma.fst
  let b := fun z => ENNReal.ofReal (cloudProduct g.val z)
  have hm : Measurable a := (Measure.measurable_rnDeriv _ _).comp sectorCountMeas
  have hn : Measurable b := (cloudProductMeas g.meas).ennreal_ofReal
  have hg : g.cloud π₀ = (sectorVolume d).withDensity (a*b) := by
    unfold SamplerProfile.cloud SamplerProfile.law sectorVolume
    rw [independentDensity π₀ g.meas g.nonneg g.int,independentCountChange ha volume,
      poissonIndependent,withDensity_mul _ hm hn]
    rfl
  refine sufficientKL ((hw.startMeas d).comp (rewindMeas d t)) (show Measurable (a*b) from hm.mul hn)
    ?_ ?_ (hw.physicalLaw hp hd ht) hg
  · exact fun z u eq => startSnapshot hd f (rewindSnapshotEq hd t z u eq)
  intro z u eq
  have he : z.1 = u.1 := by rw [← forgetSize z,← forgetSize u,eq]
  simp only [Pi.mul_apply,a,Function.comp_apply,b,← cloudProductSnapshot,he,eq]
end P23081
