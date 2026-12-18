import ZeroScale
open MeasureTheory Set Filter Real
namespace P23081
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem densityBayes {Z : X → ℝ} (hz : Measurable Z)
    (he : Q = P.withDensity (fun x => ENNReal.ofReal (exp (Z x)))) :
    bayes P Q = (∫ x, clipExp (Z x) ∂P)/2 := by
  have ht := measure_ne_top Q univ
  rw [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at ht
  have hi : Integrable (fun x => exp (Z x)) P := by
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using
      integrable_toReal_of_lintegral_ne_top hz.exp.ennreal_ofReal.aemeasurable ht
  apply likelihoodBayes hz hi
  intro s hs
  rw [Measure.real,he,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun _ => (exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (exp_pos _).le)]

theorem sufficientBayes {f : X → Y} {Z : Y → ℝ} (hf : Measurable f) (hz : Measurable Z)
    (he : Q = P.withDensity (fun x => ENNReal.ofReal (exp (Z (f x))))) :
    bayes (P.map f) (Q.map f) = bayes P Q := by
  have hd : Q.map f = (P.map f).withDensity (fun y => ENNReal.ofReal (exp (Z y))) := by
    ext s hs
    rw [he,Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
      setLIntegral_map hs hz.exp.ennreal_ofReal hf]
  have hm : Measurable (fun y => clipExp (Z y)) := by unfold clipExp; fun_prop
  letI : IsProbabilityMeasure (P.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  letI : IsProbabilityMeasure (Q.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  rw [densityBayes hz hd,densityBayes (hz.comp hf) he,integral_map hf.aemeasurable hm.aestronglyMeasurable]
  rfl

structure Snapshot where
  particles : Multiset (R3 × R3)

noncomputable def forgetLabels (z : Cloud) : Snapshot :=
  ⟨(Finset.univ : Finset (Fin z.1)).val.map (fun i => (z.2.1 i,z.2.2 i))⟩

instance snapshotSpace : MeasurableSpace Snapshot := MeasurableSpace.map forgetLabels inferInstance

theorem forgetMeas : Measurable forgetLabels := measurable_iff_le_map.mpr le_rfl

noncomputable def snapshotZ (p : R3 → ℝ) (y : Snapshot) :=
  (y.particles.map (fun z => log (p z.2))).sum

theorem snapshotFactor (p : R3 → ℝ) (z : Cloud) :
    snapshotZ p (forgetLabels z) = cloudZ p z := by
  simp only [snapshotZ,forgetLabels,Multiset.map_map,cloudZ,logRatio,Finset.sum_eq_multiset_sum]
  rfl

theorem snapshotMeas {p : R3 → ℝ} (hp : Measurable p) : Measurable (snapshotZ p) := by
  intro s hs
  apply MeasurableSpace.map_def.mpr
  rw [← preimage_comp,show snapshotZ p ∘ forgetLabels = cloudZ p from funext (snapshotFactor p)]
  exact cloudZMeas hp hs

theorem snapshotBayes {m L d : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p)
    (hm : (∫ x, M x*(p x-1)) = 0) :
    let A := initialLaw d maxwellLaw
    let B := initialLaw d (preparation p)
    bayes (A.map forgetLabels) (B.map forgetLabels) = bayes A B := by
  letI := preparationProb hp hm
  apply sufficientBayes forgetMeas (snapshotMeas hp.smooth.continuous.measurable)
  simp_rw [snapshotFactor]
  exact cloudLikelihood hp hm _

theorem recoveredSnapshot {m L d : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p)
    (hm : (∫ x, M x*(p x-1)) = 0)
    {f : Snapshot → Y} {g : Y → Snapshot} (hf : Measurable f) (hg : Measurable g)
    (hr : ∀ᵐ y ∂(initialLaw d maxwellLaw).map forgetLabels, g (f y) = y) :
    let A := initialLaw d maxwellLaw
    let B := initialLaw d (preparation p)
    bayes (A.map (f ∘ forgetLabels)) (B.map (f ∘ forgetLabels)) = bayes A B := by
  have ha : initialLaw d (preparation p) ≪ initialLaw d maxwellLaw := by
    unfold initialLaw
    rw [cloudLikelihood hp hm]
    exact withDensity_absolutelyContinuous _ _
  have hb : (initialLaw d (preparation p)).map forgetLabels ≪
      (initialLaw d maxwellLaw).map forgetLabels := ha.map forgetMeas
  dsimp only
  rw [← Measure.map_map hf forgetMeas,← Measure.map_map hf forgetMeas,
    reversibleBayes _ _ hf hg hr (hb.ae_le hr)]
  exact snapshotBayes hp hm
end P23081
