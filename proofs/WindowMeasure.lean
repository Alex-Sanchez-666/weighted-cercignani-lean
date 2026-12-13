import TailWindow
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

noncomputable def windowFactor (K : Kernel) (k R : ℝ) (w : ℝ → ℝ) (p : PairState) :=
  ENNReal.ofReal (windowRatio K k R w ‖relVel p.1‖ (collisionAngle p))

noncomputable def windowMeasure (K : Kernel) (k R : ℝ) (w : ℝ → ℝ) :=
  (collisionMeasure K).withDensity (fun z => windowFactor K k R w (pairMap z))

theorem windowFactorMeas (hw : Measurable w) (K : Kernel) (k R : ℝ) :
    Measurable (windowFactor K k R w) :=
  ((windowRatioMeas hw K k R).comp ((show Measurable (fun p : PairState => ‖relVel p.1‖) by
    unfold relVel; fun_prop).prodMk collisionAngleMeas)).ennreal_ofReal

theorem TailWindow.integral (h : TailWindow K k H R D w)
    {F : Phase → ENNReal} (hf : Measurable F) :
    (∫⁻ z, F z ∂windowMeasure K k R w) = ∫⁻ z, windowFactor K k R w (pairMap z)*F z
      ∂collisionMeasure K :=
  lintegral_withDensity_eq_lintegral_mul _ ((windowFactorMeas h.meas K k R).comp pairMapMeas) hf

theorem TailWindow.time (h : TailWindow K k H R D w)
    {F : PairState → ENNReal} (hm : Measurable F) :
    (∫⁻ z, F (exchange (pairMap z)) ∂windowMeasure K k R w) =
      ∫⁻ z, F (pairMap z) ∂windowMeasure K k R w := by
  rw [h.integral (F := fun z => F (exchange (pairMap z))) ((hm.comp exchangeMeas).comp pairMapMeas),h.integral (F := fun z => F (pairMap z)) (hm.comp pairMapMeas),
    ← kernelExchange K ((windowFactorMeas h.meas K k R).mul hm)]
  apply lintegral_congr
  intro z
  simp only [windowFactor,collisionAngleSwap]
  simp only [exchange,Prod.fst_swap,pairRelativeNorm]
  rfl

theorem TailWindow.labels (h : TailWindow K k H R D w)
    {F : PairState → ENNReal} (hm : Measurable F) :
    (∫⁻ z, F (relabel (pairMap z)) ∂windowMeasure K k R w) =
      ∫⁻ z, F (pairMap z) ∂windowMeasure K k R w := by
  rw [h.integral (F := fun z => F (relabel (pairMap z))) ((hm.comp relabelMeas).comp pairMapMeas),h.integral (F := fun z => F (pairMap z)) (hm.comp pairMapMeas),
    ← kernelRelabel K ((windowFactorMeas h.meas K k R).mul hm)]
  apply lintegral_congr
  intro z
  have he : ‖relVel (relabel (pairMap z)).1‖ = ‖relVel (pairMap z).1‖ := norm_sub_rev _ _
  simp only [windowFactor,collisionAngleLabels,he]
end P23081
