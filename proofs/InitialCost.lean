import GrandLog
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def exclusionError := 8*excludedCoeff^2 + exclusionSlope/4
theorem exclusionErrorPos : 0 < exclusionError := by
  have := exclusionSlopePos
  unfold exclusionError
  positivity

theorem exclusionRate {d : ℝ} (hd : d ∈ Ioc 0 1) :
    |d^2 * (-log (accept (d^2)⁻¹ d).toReal) - d/(12*√π)| ≤ exclusionError*d^2 := by
  have hp := hd.1
  let a := (d^2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have h1 := clusterEstimate ha hp.le
  have h2 := overlapExpansion hp.le
  let X := -log (accept a d).toReal
  have he : d^2*X - d/(12*√π) =
      d^2*(X-a^2/2*overlapMass d) + (d^2*(a^2/2))*(overlapMass d-2*exclusionSlope*d^3) := by
    unfold a exclusionSlope
    field_simp
    ring
  change |d^2*X - d/(12*√π)| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d),
    abs_of_nonneg (by positivity : 0 ≤ d^2*(a^2/2))]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg d))
    (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ d^2*(a^2/2)))).trans ?_
  have hu : d^2*(a^3*pairPenalty d)+d^2*(a^2/2)*(exclusionSlope/2*d^5) =
      8*excludedCoeff^2*d^2+exclusionSlope/4*d^3 := by
    unfold a pairPenalty
    field_simp
    ring
  rw [hu,exclusionError,add_mul]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_of_le_one_right (sq_nonneg d) hd.2])
    (div_nonneg exclusionSlopePos.le (by norm_num))

theorem initialCostExpansion (P : Measure R3) [IsProbabilityMeasure P] {d : ℝ} (hd : d ∈ Ioc 0 1) :
    let Q := ensemble (hardCenters (d^2)⁻¹ d) P
    let R := ensemble (freeCenters (d^2)⁻¹) P
    Integrable (logRN Q R) Q ∧ 0 < d^2*infoIntegral Q R ∧
    |d^2*infoIntegral Q R - d/(12*√π)| ≤ exclusionError*d^2 := by
  have hp := hd.1
  have hi := initialInformation P (show 0 < (d^2)⁻¹ by positivity) hp
  exact ⟨hi.1,hi.2.2,by dsimp only [infoIntegral]; rw [hi.2.1]; exact exclusionRate hd⟩
end P23081
