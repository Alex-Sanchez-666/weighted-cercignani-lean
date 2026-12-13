import TubeIntegral
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
def tubeCut (D : Set (ℝ × R3)) : Set R3 :=
  {z | z ≠ 0 ∧ (‖z‖, tubeNormal z) ∈ D}

theorem tubeCutMeas {D : Set (ℝ × R3)} (hm : MeasurableSet D) :
    MeasurableSet (tubeCut D) :=
  (measurableSet_singleton (0:R3)).compl.inter
    (hm.preimage (measurable_norm.prodMk tubeNormalMeas))

theorem tubeCutSide {D : Set (ℝ × R3)} {v : R3} {b : Bool}
    (hs : ∀ r n, (r,n) ∈ D → 0 < r → ‖n‖ = 1 →
      if b then 0 < inner ℝ v n else inner ℝ v n < 0) :
    tubeCut D ⊆ tubeSide v b := by
  rintro z ⟨hz,hh⟩
  exact ⟨hz,hs _ _ hh (norm_pos_iff.mpr hz) (tubeUnit hz)⟩

theorem tubeCutImage (a v : R3) {d : ℝ} (hd : 0 < d) {b : Bool}
    {D : Set (ℝ × R3)} (hm : MeasurableSet D)
    (hs : ∀ r n, (r,n) ∈ D → 0 < r → ‖n‖ = 1 →
      if b then 0 < inner ℝ v n else inner ℝ v n < 0) :
    MeasurableSet (tubePoint a v d '' tubeCut D) := by
  have hf : Measurable (tubePoint a v d) := by unfold tubePoint tubeNormal; fun_prop
  exact (tubeCutMeas hm).image_of_measurable_injOn hf ((tubeInjective a v hd b).mono (tubeCutSide hs))

theorem tubeCutIntegral (a v : R3) {d : ℝ} (hd : 0 < d) {b : Bool}
    {D : Set (ℝ × R3)} (hm : MeasurableSet D)
    (hs : ∀ r n, (r,n) ∈ D → 0 < r → ‖n‖ = 1 →
      if b then 0 < inner ℝ v n else inner ℝ v n < 0)
    {g : R3 → ENNReal} (hg : Measurable g) :
    (∫⁻ x in tubePoint a v d '' tubeCut D, g x) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ n, if (r,n) ∈ D then
        ENNReal.ofReal (d^2 * |inner ℝ v n|) * g (a + r • v - d • n) else 0 ∂surface := by
  rw [tubeIntegral a v hd b (tubeCutMeas hm) (tubeCutSide hs) hg]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  apply lintegral_congr_ae
  filter_upwards [surfaceUnit] with n hn
  have hp : 0 < r := hr
  obtain ⟨he,hu⟩ := tubePolar hp hn
  have hz : r • n ≠ 0 := norm_pos_iff.mp (he.symm ▸ hp : 0 < ‖r • n‖)
  simp only [tubeCut,mem_setOf_eq,hz,ne_eq,not_false_eq_true,true_and,he,hu]
end P23081
