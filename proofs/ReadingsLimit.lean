import FourReadings
open MeasureTheory Real Filter Set Topology
namespace P23081
noncomputable def windowAverage (T : ℝ) :=
  (ENNReal.ofReal T)⁻¹ • (volume.restrict (Icc 0 T))

theorem windowProbability {T : ℝ} (ht : 0 < T) : IsProbabilityMeasure (windowAverage T) := by
  constructor
  rw [windowAverage,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc,
    sub_zero,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]

theorem windowSupport (T : ℝ) : ∀ᵐ r ∂windowAverage T, r ∈ Icc 0 T := by
  rw [ae_iff,windowAverage,Measure.smul_apply,smul_eq_mul]
  change _ * (volume.restrict (Icc 0 T)) (Icc 0 T)ᶜ = 0
  rw [Measure.restrict_apply measurableSet_Icc.compl]; simp

theorem windowIntegral {T : ℝ} (ht : 0 < T) (u : ℝ → ℝ) :
    (∫ r, u r ∂windowAverage T) = T⁻¹ * ∫ r in Icc 0 T, u r := by
  rw [windowAverage,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal ht.le,smul_eq_mul]

theorem readingsLimit {ι : Type*} {l : Filter ι} {T t θ : ℝ} {h : R3 → ℝ}
    {A B : ℝ} {d e : ι → ℝ} {f : ι → GasField} {F : ι → Cloud → ℝ → Cloud}
    (hp : GasProfile h) (hT : 0 < T) (ht : t ∈ Icc 0 T) (hq : θ ∈ Ioc 0 1)
    (hw : ∀ i, CloudWindow h T (e i) A B (f i))
    (hd : ∀ i, d i ∈ Ioc 0 1) (he : ∀ i, 0 < e i)
    (hf : ∀ i, Measurable (Function.uncurry (F i)))
    (hc : ∀ i, ∀ r ∈ Icc 0 T, TwoCorrelations
      ((initialEnsemble h (e i) (d i)).map (fun z => F i z r)) (f i) r (d i) θ)
    (hs : Tendsto (fun i => (d i)^θ/(e i)^2) l (𝓝 0)) :
    Tendsto (fun i => (initialEnsemble h (e i) (d i)).real
      (fourReadings (F i) (windowAverage T) t (d i) (e i))) l (𝓝 1) := by
  haveI := windowProbability hT
  haveI hP (i : ι) : IsProbabilityMeasure (initialEnsemble h (e i) (d i)) := by
    haveI := (hw i).prepared hp
    exact cloudProb _ (hardNormalized (by positivity) _)
  have hh : Tendsto (fun i => missRate (e i) (d i) θ) l (𝓝 0) := by
    have hv := hs.const_mul (16*((9+4*ballCap)*3^2))
    rw [mul_zero] at hv
    simpa only [missRate,mul_div_assoc,mul_assoc] using hv
  exact detectionLimit hh (Eventually.of_forall fun i =>
    (hw i).detectReadings hp (he i) ht (hd i) hq (hf i) (windowSupport T) (hc i))
end P23081
