import SectorEntropy
open MeasureTheory Real Set Filter
namespace P23081

theorem conservedInfo {X : Type*} [MeasurableSpace X] {μ P : Measure X} [IsFiniteMeasure P]
    {w : X → ENNReal} {s r : X → ℝ} {F G : X → X}
    (hw : Measurable w) (hs : Measurable s) (hr : Measurable r)
    (hp : P = μ.withDensity w) (hf : MeasurePreserving F μ μ)
    (hg : Measurable G) (hinv : ∀ᵐ x ∂μ, G (F x) = x)
    [SigmaFinite (tiltRef μ s)] [SigmaFinite (tiltRef μ r)]
    (hi : Integrable (fun x => log (w x).toReal) P) (hj : Integrable s P)
    (hk : Integrable r (P.map F)) :
    infoIntegral (P.map F) (tiltRef μ r) - infoIntegral P (tiltRef μ s) =
      (∫ x, s x ∂P) - ∫ x, r x ∂P.map F := by
  have hu := transportLikelihood hf.measurable hg hinv hw hp
  rw [hf.map_eq] at hu
  have ha : P ≪ μ := by rw [hp]; exact withDensity_absolutelyContinuous _ _
  have hm := (hw.comp hg).ennreal_toReal.log
  have he : (fun x => log (w x).toReal) =ᵐ[P] (fun x => log ((w ∘ G) x).toReal) ∘ F := by
    filter_upwards [ha.ae_le hinv] with x hx
    simp [hx]
  have hl := (integrable_map_measure hm.aestronglyMeasurable hf.measurable.aemeasurable).mpr
    (hi.congr he)
  rw [(tiltInfo hw hs hp hi hj).2,(tiltInfo (hw.comp hg) hr hu hl hk).2,
    integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable,integral_congr_ae he]
  simp only [Function.comp_apply]
  ring

noncomputable def particleSum (a : GasState → ℝ) (z : Cloud) :=
  ∑ i : Fin z.1, a (z.2.1 i,z.2.2 i)

theorem particleSumMeas {a : GasState → ℝ} (ha : Measurable a) : Measurable (particleSum a) := by
  apply cloudMeas
  intro n
  change Measurable (fun z : Sector n => ∑ i : Fin n, a (z.1 i,z.2 i))
  exact Finset.measurable_sum _ fun i _ => ha.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

noncomputable def kineticRef (μ : Measure Cloud) (u : GasState → ℝ) :=
  tiltRef μ (particleSum (fun z => log (u z)))
noncomputable def kineticCost (δ : ℝ) (P μ : Measure Cloud) (u : GasState → ℝ) :=
  δ^2*infoIntegral P (kineticRef μ u)

def FirstIntensity (δ : ℝ) (P : Measure Cloud) (p : GasState → ℝ) : Prop :=
  ∀ a : GasState → ℝ, Measurable a → Integrable (fun z => p z*a z) →
    Integrable (particleSum a) P ∧ δ^2*(∫ z, particleSum a z ∂P) = ∫ z, p z*a z

theorem sectorDifference {δ : ℝ} {P μ : Measure Cloud} [IsFiniteMeasure P]
    {w : Cloud → ENNReal} {F G : Cloud → Cloud} {p q u v : GasState → ℝ}
    (hw : Measurable w) (hp : P = μ.withDensity w) (hf : MeasurePreserving F μ μ)
    (hg : Measurable G) (hinv : ∀ᵐ x ∂μ, G (F x) = x)
    (hi : Integrable (fun x => log (w x).toReal) P)
    (hu : Measurable u) (hv : Measurable v)
    [SigmaFinite (kineticRef μ u)] [SigmaFinite (kineticRef μ v)]
    (h0 : FirstIntensity δ P p) (ht : FirstIntensity δ (P.map F) q)
    (h1 : Integrable (fun z => p z*log (u z))) (h2 : Integrable (fun z => q z*log (v z))) :
    kineticCost δ (P.map F) μ v - kineticCost δ P μ u = crossLog p u - crossLog q v := by
  obtain ⟨hj,he⟩ := h0 _ hu.log h1
  obtain ⟨hk,hd⟩ := ht _ hv.log h2
  haveI : SigmaFinite (tiltRef μ (particleSum (fun z => log (u z)))) := by
    change SigmaFinite (kineticRef μ u); infer_instance
  haveI : SigmaFinite (tiltRef μ (particleSum (fun z => log (v z)))) := by
    change SigmaFinite (kineticRef μ v); infer_instance
  have hl := conservedInfo hw (particleSumMeas hu.log) (particleSumMeas hv.log)
    hp hf hg hinv hi hj hk
  unfold kineticCost kineticRef crossLog
  rw [← mul_sub,hl,mul_sub,he,hd]
end P23081
