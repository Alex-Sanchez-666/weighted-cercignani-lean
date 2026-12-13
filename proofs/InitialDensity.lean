import InitialReference
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem CloudWindow.initialMass (hw : CloudWindow h T e A B f) (hp : GasProfile h) :
    (∫ z, gasSection f 0 z) = 1 := by
  haveI := hw.prepared hp
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  have hu : ∀ z, 0 ≤ gasSection f 0 z := fun z => hw.mild.nonneg 0 hz _ _
  have he : profileLaw (gasSection f 0) univ = 1 := by rw [hw.initialLaw hp,measure_univ]
  rw [profileLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hw.sectionInt hz) (Eventually.of_forall hu)] at he
  have hh := congrArg ENNReal.toReal he
  rwa [ENNReal.toReal_ofReal (integral_nonneg hu),ENNReal.toReal_one] at hh

theorem CloudWindow.initialReference (hw : CloudWindow h T e A B f) (hp : GasProfile h) (d : ℝ) :
    kineticRef (sectorVolume d) (gasSection f 0) =
    ensemble (freeCenters (d^2)⁻¹) (preparation (perturb h e)) := by
  haveI := hw.prepared hp
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  rw [kineticReference (u := gasSection f 0) d (hw.mild.sectionMeas 0)
    (fun z => hw.mild.strictPos hw.time hw.small hz _ _) (hw.sectionInt hz),
    hw.initialLaw hp,poissonSplit]

theorem conditionedDensity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (c : ENNReal) {u : X → ℝ} (hu : Measurable u) :
    ∃ w : X → ENNReal, Measurable w ∧ c • (tiltRef μ u).restrict s = μ.withDensity w := by
  let v := s.indicator (fun _ => c)
  have hv : Measurable v := measurable_const.indicator hs
  refine ⟨(fun x => ENNReal.ofReal (exp (u x))) * v,hu.exp.ennreal_ofReal.mul hv,?_⟩
  rw [withDensity_mul μ hu.exp.ennreal_ofReal hv]
  unfold v
  rw [withDensity_indicator hs,withDensity_const]
  rfl

theorem CloudWindow.initialDensity (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    {d θ : ℝ} (hd : 0 < d) {p : GasState → ℝ}
    (h0 : FirstIntensity d (initialEnsemble h e d) p)
    (ha : ReadoutApproximation f 0 (d^θ) p) :
    ∃ w : Cloud → ENNReal, Measurable w ∧
      initialEnsemble h e d = (sectorVolume d).withDensity w ∧
      Integrable (fun x => log (w x).toReal) (initialEnsemble h e d) := by
  haveI := hw.prepared hp
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  haveI : IsProbabilityMeasure (initialEnsemble h e d) :=
    cloudProb _ (hardNormalized (by positivity) d)
  let u := gasSection f 0
  let s := particleSum (fun z => log (u z))
  have hu : Measurable u := hw.mild.sectionMeas 0
  have hs : Measurable s := particleSumMeas hu.log
  haveI : IsProbabilityMeasure (tiltRef (sectorVolume d) s) :=
    hw.referenceProb hz (hw.initialMass hp) d
  have hc : initialEnsemble h e d =
      ((tiltRef (sectorVolume d) s) (noOverlap d))⁻¹ •
      (tiltRef (sectorVolume d) s).restrict (noOverlap d) := by
    have he : tiltRef (sectorVolume d) s = _ := hw.initialReference hp d
    rw [he]
    exact hardConditioned _ _ _
  obtain ⟨w,hm,he⟩ := conditionedDensity (μ := sectorVolume d) (noOverlapMeas d)
    (((tiltRef (sectorVolume d) s) (noOverlap d))⁻¹) hs
  have hh := hc.trans he
  have hi : Integrable s (initialEnsemble h e d) :=
    (h0 _ hu.log (hw.crossInt hz ha.meas ha.nonneg ha.momentInt)).1
  have hj : Integrable (logRN (initialEnsemble h e d) (tiltRef (sectorVolume d) s))
      (initialEnsemble h e d) := (integrable_const _).congr (conditionedLog (noOverlapMeas d) hc).symm
  refine ⟨w,hm,hh,(hj.add hi).congr ?_⟩
  filter_upwards [tiltLog hm hs hh] with x hx
  simp only [Pi.add_apply,hx,sub_add_cancel]
end P23081
