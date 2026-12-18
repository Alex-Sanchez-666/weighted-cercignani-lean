import KineticReference
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def informationCost (δ : ℝ) (P : Measure Cloud) (u : GasState → ℝ) :=
  δ^2*infoIntegral P (poissonCloud (δ^2)⁻¹ (profileLaw u))

variable {T e A B t δ θ : ℝ} {h : R3 → ℝ} {f : GasField}
theorem CloudWindow.sectionInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    Integrable (gasSection f t) := by
  refine (hw.weightInt ht).mono' (hw.mild.sectionMeas t).aestronglyMeasurable ?_
  filter_upwards with z
  have hh : 0 ≤ gasSection f t z := hw.mild.nonneg t ht _ _
  rw [Real.norm_eq_abs,abs_of_nonneg hh]
  exact le_mul_of_one_le_left hh (weightOne _ _)

theorem CloudWindow.referenceProb (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hn : (∫ z, gasSection f t z) = 1) (δ : ℝ) :
    IsProbabilityMeasure (kineticRef (sectorVolume δ) (gasSection f t)) := by
  have hh : ∀ z, 0 < gasSection f t z := fun z => hw.mild.strictPos hw.time hw.small ht _ _
  haveI := profileLawProb hh (hw.sectionInt ht) hn
  rw [kineticReference (u := gasSection f t) δ (hw.mild.sectionMeas t) hh (hw.sectionInt ht)]
  exact poissonCloudProb (by positivity) _

theorem CloudWindow.costEq (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (δ : ℝ) (P : Measure Cloud) : informationCost δ P (gasSection f t) =
      kineticCost δ P (sectorVolume δ) (gasSection f t) := by
  have hh : ∀ z, 0 < gasSection f t z := fun z => hw.mild.strictPos hw.time hw.small ht _ _
  rw [kineticCost,kineticReference (u := gasSection f t) δ (hw.mild.sectionMeas t) hh (hw.sectionInt ht)]
  rfl

theorem informationBridge {P : Measure Cloud} [IsProbabilityMeasure P]
    {w : Cloud → ENNReal} {F G : Cloud → Cloud} {p q : GasState → ℝ}
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hm : Measurable w) (hp : P = (sectorVolume δ).withDensity w)
    (hf : MeasurePreserving F (sectorVolume δ) (sectorVolume δ))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume δ, G (F x) = x)
    (hi : Integrable (fun x => log (w x).toReal) P)
    (h0 : FirstIntensity δ P p) (h1 : FirstIntensity δ (P.map F) q)
    (ha : ReadoutApproximation f 0 (δ^θ) p) (hb : ReadoutApproximation f t (δ^θ) q)
    (hn : (∫ z, gasSection f 0 z) = 1) (hn' : (∫ z, gasSection f t z) = 1)
    (hEntropy : crossLog (gasSection f 0) (gasSection f 0) -
      crossLog (gasSection f t) (gasSection f t) = gasBudget f t) :
    |informationCost δ (P.map F) (gasSection f t) - informationCost δ P (gasSection f 0) -
      gasBudget f t| ≤ 2*logTestConst*bridgeScale δ θ := by
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  haveI := hw.referenceProb hz hn δ
  haveI := hw.referenceProb ht hn' δ
  have hu : Measurable (gasSection f 0) := hw.mild.sectionMeas 0
  have hv : Measurable (gasSection f t) := hw.mild.sectionMeas t
  have hs := sectorDifference hm hp hf hg hinv hi hu hv h0 h1
    (hw.crossInt hz ha.meas ha.nonneg ha.momentInt) (hw.crossInt ht hb.meas hb.nonneg hb.momentInt)
  rw [hw.costEq ht,hw.costEq hz,hs,← hEntropy]
  have h2 := abs_le.mp (ha.logRate hw hz hd hq)
  have h3 := abs_le.mp (hb.logRate hw ht hd hq)
  rw [abs_le]
  constructor <;> linarith
end P23081
