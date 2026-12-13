import UniformDraw
open MeasureTheory Real Set Filter
namespace P23081
noncomputable section

def drawMeasure (P : Measure Cloud) (s : ℕ) (w : Cloud → ℝ) :=
  (densityLaw P w).bind (draw s)
def drawNormalized (P : Measure Cloud) (s : ℕ) (w : Cloud → ℝ) :=
  ENNReal.ofReal ((∫ z, w z ∂P)⁻¹) • drawMeasure P s w

variable {P : Measure Cloud} {s : ℕ} {w : Cloud → ℝ} {E : Set (GasTuple s)}
theorem drawMeasureApply (hm : Measurable w) (hn : ∀ z, 0 ≤ w z) (hi : Integrable w P)
    (hE : MeasurableSet E) :
    drawMeasure P s w E = ENNReal.ofReal (∫ z, w z * drawEvent E z ∂P) := by
  have hk : Measurable (drawEvent E) := (drawEventMeas hE).ennreal_toReal
  have hl (z) := mul_nonneg (hn z) (drawBounds E z).1
  have hj : Integrable (fun z => w z * drawEvent E z) P :=
    hi.mono' (hm.mul hk).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hl z)]
      exact mul_le_of_le_one_right (hn z) (drawBounds E z).2)
  rw [drawMeasure,Measure.bind_apply hE (drawMeas s).aemeasurable,densityLaw,
    lintegral_withDensity_eq_lintegral_mul P hm.ennreal_ofReal (drawEventMeas hE),
    ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hl)]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_mul (hn z),drawEvent,ENNReal.ofReal_toReal ((drawLe E z).trans_lt ENNReal.one_lt_top).ne]
  rfl

theorem drawNormalizedApply (hm : Measurable w) (hn : ∀ z, 0 ≤ w z) (hi : Integrable w P)
    (hE : MeasurableSet E) :
    (drawNormalized P s w).real E = selected P w (drawEvent E) := by
  rw [Measure.real,drawNormalized,Measure.smul_apply,smul_eq_mul,drawMeasureApply hm hn hi hE,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (integral_nonneg hn)),
    ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg (hn z) (drawBounds E z).1),
    selected,div_eq_mul_inv,mul_comm]

theorem drawMeasureMass (hm : Measurable w) (hn : ∀ z, 0 ≤ w z) (hi : Integrable w P)
    (hz : ∀ z, w z * eligible s z = w z) :
    drawMeasure P s w univ = ENNReal.ofReal (∫ z, w z ∂P) := by
  rw [drawMeasureApply hm hn hi MeasurableSet.univ]
  simp_rw [drawOne,hz]

theorem drawProbability (hm : Measurable w) (hn : ∀ z, 0 ≤ w z) (hi : Integrable w P)
    (hz : ∀ z, w z * eligible s z = w z) (hp : 0 < ∫ z, w z ∂P) :
    IsProbabilityMeasure (drawNormalized P s w) := by
  constructor
  rw [drawNormalized,Measure.smul_apply,smul_eq_mul,drawMeasureMass hm hn hi hz,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]
end
end P23081
