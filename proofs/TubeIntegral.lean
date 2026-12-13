import TubeBranch
open MeasureTheory Real Set Filter
namespace P23081

theorem tubeNormalMeas : Measurable tubeNormal := by unfold tubeNormal; fun_prop

theorem tubePolar {r : ℝ} {n : R3} (hr : 0 < r) (hn : ‖n‖ = 1) :
    ‖r • n‖ = r ∧ tubeNormal (r • n) = n := by
  have he : ‖r • n‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn,mul_one]
  exact ⟨he,by rw [tubeNormal,he,inv_smul_smul₀ hr.ne']⟩

theorem tubeIntegral (a v : R3) {d : ℝ} (hd : 0 < d) (b : Bool)
    {S : Set R3} (hm : MeasurableSet S) (hs : S ⊆ tubeSide v b)
    {g : R3 → ENNReal} (hg : Measurable g) :
    (∫⁻ x in tubePoint a v d '' S, g x) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ n, @ite ENNReal (r • n ∈ S) (Classical.propDecidable _) (
        ENNReal.ofReal (d^2 * |inner ℝ v n|) * g (a + r • v - d • n)) 0 ∂surface := by
  classical
  let F := fun z : R3 => ENNReal.ofReal |(d/‖z‖)^2 * inner ℝ v (tubeNormal z)| * g (tubePoint a v d z)
  have hf : Measurable F := by
    unfold F tubePoint tubeNormal
    fun_prop
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun z hz => (tubeDiff a v d (hs hz).1).hasFDerivAt.hasFDerivWithinAt)
    ((tubeInjective a v hd b).mono hs)]
  calc
    _ = ∫⁻ z in S, F z := by
      apply setLIntegral_congr_fun hm
      intro z hz
      simp only [F,tubeJacobian a v d (hs hz).1]
    _ = _ := by
      rw [← lintegral_indicator hm,sphereRadial (hf.indicator hm)]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hp : 0 < r := hr
      dsimp only
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [surfaceUnit] with n hn
      obtain ⟨he,hu⟩ := tubePolar hp hn
      by_cases h : r • n ∈ S
      · rw [if_pos h,indicator_of_mem h]
        simp only [F,tubePoint,he,hu,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg r),
          abs_mul,abs_of_nonneg (sq_nonneg (d/r))]
        congr 2
        field_simp
      rw [if_neg h,indicator_of_notMem h,mul_zero]
end P23081
