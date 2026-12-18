import InitialSampler
open MeasureTheory InformationTheory Real Set Filter
namespace P23081

noncomputable def baselineError :=
  2*(exclusionError+countCostConst+2*excludedCoeff^2+exclusionSlope/2)

theorem countCostNonneg : 0 ≤ countCostConst := by
  have := excludedPos
  unfold countCostConst
  positivity

theorem baselineErrorPos : 0 < baselineError := by
  have := exclusionErrorPos
  have := countCostNonneg
  have := exclusionSlopePos
  unfold baselineError
  positivity

theorem baselineEstimate {d m C J K G : ℝ} (hd : d ∈ Ioc 0 1)
    (hm : 1-excludedCoeff*d ≤ m ∧ m ≤ 1)
    (hj : |J-d/(12*√π)| ≤ exclusionError*d^2)
    (hk : K ∈ Icc 0 countCostConst) (hg : G ∈ Icc 0 (2*(excludedCoeff*d)^2))
    (he : J = d^2*K+m*(C+G)) :
    |C-d/(12*√π)| ≤ baselineError*d^2 := by
  have hp := hd.1
  have hh : 1/2 ≤ m := by linarith [initialSmall hd,hm.1]
  have h₀ := mul_nonneg (sq_nonneg d) hk.1
  have h₁ := mul_le_mul_of_nonneg_left hk.2 (sq_nonneg d)
  have h₂ := mul_nonneg (show 0 ≤ m by linarith) hg.1
  have h₃ := (mul_le_of_le_one_left hg.1 hm.2).trans hg.2
  have h₄ := mul_le_mul_of_nonneg_right hm.2 (mul_pos exclusionSlopePos hp).le
  have h₅ := mul_le_mul_of_nonneg_right
    (show 1-d/2 ≤ m by linarith [hm.1,mul_le_mul_of_nonneg_right excludedSmall hp.le])
    (mul_pos exclusionSlopePos hp).le
  have hn := mul_le_mul_of_nonneg_right hh (mul_nonneg baselineErrorPos.le (sq_nonneg d))
  have hx : d/(12*√π) = exclusionSlope*d := by unfold exclusionSlope; ring
  rw [hx] at hj ⊢
  have hz := mul_nonneg countCostNonneg (sq_nonneg d)
  have hw := mul_nonneg exclusionSlopePos.le (sq_nonneg d)
  have hv := mul_nonneg (sq_nonneg excludedCoeff) (sq_nonneg d)
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith)
  rw [← abs_of_pos (show 0 < m by linarith),← abs_mul,abs_of_pos (show 0 < m by linarith)]
  unfold baselineError at hn ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hj).1],by linarith [(abs_le.mp hj).2]⟩

theorem CloudWindow.initialBaseline {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (hd : d ∈ Ioc 0 1) :
    let C := samplingCost (initialEnsemble h e d) (countLaw (d^2)⁻¹ d) (meanN (d^2)⁻¹ d)
    C ≠ ⊤ ∧ |C.toReal-d/(12*√π)| ≤ baselineError*d^2 := by
  obtain ⟨hf,_,he⟩ := hw.initialBest hp hd
  have hn : 0 < meanN (d^2)⁻¹ d := pos_of_mul_pos_right
    (show 0 < d^2*meanN (d^2)⁻¹ d by linarith [(scaledMean hd.1).1,initialSmall hd]) (sq_nonneg d)
  have hg := (hw.firstKL hp hd).2
  rw [← hw.firstMass hp hd] at hg
  refine ⟨ENNReal.div_ne_top hf (ENNReal.ofReal_pos.mpr hn).ne',?_⟩
  exact baselineEstimate hd (scaledMean hd.1) (hw.initialCost hp hd).2
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal countCostNonneg (countKL hd)⟩
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal (by positivity) hg⟩ he
end P23081
