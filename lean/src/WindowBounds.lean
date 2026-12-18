import WindowTest
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

open Metric
variable {S T : Set R3}

noncomputable def windowEnergy (K : Kernel) (k R : ℝ) (w : ℝ → ℝ) (g : R3 → ℝ) (S T : Set R3) :=
  ∫⁻ z, windowTest g S T z.1 ∂windowMeasure K k R w

theorem TailWindow.upperEnergy (h : TailWindow K k H R D w)
    (hg : Measurable g) (hi : Integrable (fun x => velocityDensity k x * g x^2))
    (hs : MeasurableSet S) (ht : MeasurableSet T) :
    windowEnergy K k R w g S T ≤
      ENNReal.ofReal (localEnergy k g S * ∫ y in T, partnerDensity k y) := by
  rw [windowEnergy,h.marginal (windowTestMeas hg hs ht),
    energyPair (partnerIntegrable k) (fun y => (partnerDensityPos k y).le) hi hs ht]
  apply lintegral_mono
  intro p
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (windowUpper h.radius k p.1 p.2)) (zero_le _)

noncomputable def unitSpeed := closedBall (0:R3) 1
theorem unitSpeedMeas : MeasurableSet unitSpeed := measurableSet_closedBall

noncomputable def unitFraction := ∫ x in unitSpeed, M x

theorem TailWindow.lowerEnergy (h : TailWindow K k H R D w)
    (hg : Measurable g) (hi : Integrable (fun x => velocityDensity k x * g x^2)) :
    ENNReal.ofReal (localEnergy k g (outerSpeed (R+1))*unitFraction) ≤
      ENNReal.ofReal ((4:ℝ)^|k|) * windowEnergy K k R w g (outerSpeed (R+1)) unitSpeed := by
  rw [unitFraction,energyPair maxwellInt (fun x => (Mpos x).le) hi (outerMeas _) unitSpeedMeas,
    windowEnergy,h.marginal (windowTestMeas hg (outerMeas _) unitSpeedMeas),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  rintro ⟨x,y⟩
  dsimp only
  by_cases hh : (x,y) ∈ outerSpeed (R+1) ×ˢ unitSpeed
  · have hy : ‖y‖ ≤ 1 := by simpa [unitSpeed,mem_closedBall] using hh.2
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (windowLower h.radius k hh.1 hy)) (zero_le _)
  simp only [windowTest,indicator_of_notMem hh,mul_zero,le_refl]
end P23081
