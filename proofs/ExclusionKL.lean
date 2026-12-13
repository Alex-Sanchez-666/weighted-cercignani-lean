import Exclusion
open MeasureTheory Real Filter Set
namespace P23081

noncomputable def logRN {X : Type*} [MeasurableSpace X] (P Q : Measure X) (x : X) :=
  log ((P.rnDeriv Q x).toReal)

theorem conditionedLog {X : Type*} [MeasurableSpace X] {P Q : Measure X} [SigmaFinite Q]
    {s : Set X} (hs : MeasurableSet s) {c : ENNReal} (he : P = c • Q.restrict s) :
    logRN P Q =ᵐ[P] fun _ => log c.toReal := by
  let f := s.indicator (fun _ => c)
  have hf : Measurable f := measurable_const.indicator hs
  have hw : P = Q.withDensity f := by
    rw [show f = s.indicator (fun _ => c) from rfl,withDensity_indicator hs,withDensity_const,he]
  have ha : P ≪ Q := hw.symm ▸ withDensity_absolutelyContinuous Q f
  have hb : P ≪ Q.restrict s := by
    rw [he,← withDensity_const]
    exact withDensity_absolutelyContinuous _ _
  have hr : P.rnDeriv Q =ᵐ[Q] f := by rw [hw]; exact Measure.rnDeriv_withDensity Q hf
  filter_upwards [ha.ae_eq hr,hb.ae_le (ae_restrict_mem hs)] with x hx hy
  simp [logRN,hx,f,hy]

theorem initialInformation (P : Measure R3) [IsProbabilityMeasure P]
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    let Q := ensemble (hardCenters a d) P
    let R := ensemble (freeCenters a) P
    Integrable (logRN Q R) Q ∧
    (∫ x, logRN Q R x ∂Q) = -log (accept a d).toReal ∧
    0 < d^2 * (∫ x, logRN Q R x ∂Q) := by
  letI := cloudProb P (hardNormalized ha.le d)
  letI := cloudProb P (freeNormalized ha.le)
  have h := conditionedLog (noOverlapMeas d) (hardConditioned P a d)
  rw [acceptProb,ENNReal.toReal_inv,Real.log_inv] at h
  dsimp only
  refine ⟨(integrable_const _).congr h.symm,?_,?_⟩
  · rw [integral_congr_ae h]; simp
  rw [integral_congr_ae h,integral_const,measureReal_univ_eq_one,one_smul]
  have ht := acceptStrict ha hd
  have hf := (ht.trans ENNReal.one_lt_top).ne
  have hp := ENNReal.toReal_pos (acceptBounds ha.le d).1.ne' hf
  have hu := (ENNReal.toReal_lt_toReal hf ENNReal.one_ne_top).mpr ht
  rw [ENNReal.toReal_one] at hu
  exact mul_pos (sq_pos_of_pos hd) (neg_pos.mpr (Real.log_neg hp hu))
end P23081
