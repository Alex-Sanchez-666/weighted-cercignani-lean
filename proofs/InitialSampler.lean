import ThreeWay
open MeasureTheory InformationTheory Set Filter Real
namespace P23081
variable {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}

theorem conditionedFiniteKL {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsFiniteMeasure P] [IsProbabilityMeasure Q]
    {s : Set X} (hs : MeasurableSet s) {c : ENNReal} (he : P = c • Q.restrict s) :
    klDiv P Q ≠ ⊤ := by
  have ha : P ≪ Q := by
    rw [he]
    intro E hE
    rw [Measure.smul_apply,Measure.restrict_le_self.absolutelyContinuous hE,smul_zero]
  exact klDiv_ne_top_iff.mpr ⟨ha,(integrable_const _).congr (conditionedLog hs he).symm⟩

theorem CloudWindow.initialFiniteKL (hw : CloudWindow h T e A B f) (hp : GasProfile h) (d : ℝ) :
    klDiv (initialEnsemble h e d) (poissonCloud (d^2)⁻¹ (profileLaw (gasSection f 0))) ≠ ⊤ := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  haveI : IsProbabilityMeasure (profileLaw (gasSection f 0)) :=
    densityProbability (fun z => hw.mild.nonneg 0 (left_mem_Icc.mpr hw.time.pos.le) _ _)
      (hw.sectionInt (left_mem_Icc.mpr hw.time.pos.le)) (hw.initialMass hp)
  haveI := poissonCloudProb (by positivity : 0 ≤ (d^2)⁻¹) (profileLaw (gasSection f 0))
  apply conditionedFiniteKL (noOverlapMeas d) (c :=
    (poissonCloud (d^2)⁻¹ (profileLaw (gasSection f 0)) (noOverlap d))⁻¹)
  rw [hw.initialLaw hp,poissonSplit]
  exact hardConditioned _ _ _

theorem CloudWindow.initialBest (hw : CloudWindow h T e A B f) (hp : GasProfile h) (hd : d ∈ Ioc 0 1) :
    let P := initialEnsemble h e d
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let u := normalizedOne (firstProfile f d)
    samplerInf P π₀ ≠ ⊤ ∧
    (∀ g : SamplerProfile, klDiv P (g.cloud π₀) = samplerInf P π₀ ↔ g.val =ᵐ[volume] u) ∧
    informationCost d P (gasSection f 0) =
      d^2*(klDiv π₀ (poissonLaw (d^2)⁻¹)).toReal +
      d^2*n*((samplingCost P π₀ n).toReal +
        (klDiv (profileLaw u) (profileLaw (gasSection f 0))).toReal) := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  let b : SamplerProfile := ⟨gasSection f 0,hw.mild.sectionMeas 0,
    fun _ => hw.mild.nonneg 0 hz _ _,hw.sectionInt hz,hw.initialMass hp⟩
  obtain ⟨hi,hx,_,_,ha,hj,_⟩ := hw.initialThin hp hd
  have hv : 0 < ∫ x, firstProfile f d x := by linarith [hx.1,initialSmall hd]
  have hn (x) := (hw.firstPos hd.1 (initialSmall hd) x).le
  let u : SamplerProfile := ⟨normalizedOne (firstProfile f d),(hw.firstMeas hd.1).div_const _,
    fun x => div_nonneg (hn x) hv.le,hi.div_const _,by unfold normalizedOne; rw [integral_div,div_self hv.ne']⟩
  have hh := (hw.initialIntensity hp hd.1 (initialSmall hd)).pooling hd.1 (hw.firstMeas hd.1) hn hi hv
  have he : (∫ z, count z ∂initialEnsemble h e d) = meanN (d^2)⁻¹ d :=
    initialMean (preparation (perturb h e)) hd.1
  rw [he] at hh
  exact threeWay (b := b) (u := u) hd (countProjection _ (by positivity) d) hh
    (fun _ => hw.mild.strictPos hw.time hw.small hz _ _) (hw.initialFiniteKL hp d)
    (klDiv_ne_top_iff.mpr ⟨ha,hj⟩)
end P23081
