import ReviewThermal
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {h : R3 → ℝ} {T e A B d t L : ℝ} {f : GasField}

theorem CloudWindow.testingInformation (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) (hl : 0 < L) (hh : ∀ x, |h x| ≤ L)
    (he : 0 < e) (hs : e*L ≤ 1/2) :
    let obs := fun a s => (initialEnsemble h a d).map (fun z => forgetLabels (evolve d z s))
    let J := fun s => klDiv (obs e s) (obs 0 s)
    let n := meanN (d^2)⁻¹ d
    J t = J 0 ∧ J t ≠ ⊤ ∧ (J t).toReal = n*kineticInitial h e ∧
    |kineticInitial h e - e^2*energy 0 h/2| ≤ e^3*L*energy 0 h ∧
    |(J t).toReal - n*(e^2*energy 0 h/2)| ≤ n*(e^3*L*energy 0 h) := by
  intro obs J n
  let P := initialEnsemble h e d
  let Q := P23081.initialLaw d maxwellLaw
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure P := cloudProb _ (hardNormalized (by positivity) d)
  haveI : IsProbabilityMeasure Q := initialProb _ _
  have hr := smallRatio hp.smooth hp.compact hl hh he hs
  have ha : P ≪ Q := by
    unfold P initialEnsemble
    rw [cloudLikelihood hr (perturbMassZero hp e)]
    exact withDensity_absolutelyContinuous _ _
  have hJ (s : ℝ) (hu : 0 ≤ s) : J s = klDiv P Q := by
    have hj := hw.forgetPhysical hp hd hu
    dsimp only at hj
    rw [Measure.map_map forgetMeas (evolveAt d s),Measure.map_map forgetMeas (evolveAt d s)] at hj
    refine hj.trans ?_
    rw [referenceEnsemble]
    exact flowKL hd hu ha (nullCloudAC d)
  obtain ⟨_,_,hi,hk,hc⟩ := hardInformation hd hp.smooth hp.compact hp.mass hl hh he hs
  have hn : (∫ z, count z ∂P) = n := initialMean (preparation (perturb h e)) hd
  rw [hJ t ht,hJ 0 le_rfl,kineticInitialEq hp hl hh he hs]
  refine ⟨rfl,klDiv_ne_top_iff.mpr ⟨ha,hi⟩,?_⟩
  rw [toReal_klDiv_of_measure_eq ha (by simp),← hn]
  exact ⟨hk,kineticCubic hp.smooth hp.compact hl hh he hs,hc⟩
end P23081
