import WindowPowers
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

open Metric
variable {S T : Set R3}

noncomputable def outerSpeed (H : ℝ) := {x : R3 | H ≤ ‖x‖}

theorem outerMeas (H : ℝ) : MeasurableSet (outerSpeed H) :=
  measurableSet_le measurable_const measurable_id.norm

noncomputable def localEnergy (k : ℝ) (g : R3 → ℝ) (S : Set R3) :=
  ∫ x in S, velocityDensity k x * g x^2

noncomputable def windowTest (g : R3 → ℝ) (S T : Set R3) (p : SpinDomain) :=
  (S ×ˢ T).indicator (fun z => ENNReal.ofReal (g z.1^2)) p

theorem windowTestMeas (hg : Measurable g) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    Measurable (windowTest g S T) :=
  ((hg.comp measurable_fst).pow_const 2).ennreal_ofReal.indicator (hs.prod ht)

theorem energyPair {b : R3 → ℝ} (hb : Integrable b) (hn : ∀ y, 0 ≤ b y)
    (hi : Integrable (fun x => velocityDensity k x * g x^2))
    (hs : MeasurableSet S) (ht : MeasurableSet T) :
    ENNReal.ofReal (localEnergy k g S * ∫ y in T, b y) =
      ∫⁻ p, ENNReal.ofReal (velocityDensity k p.1*b p.2)*windowTest g S T p
        ∂(volume : Measure R3).prod volume := by
  let F := S.indicator (fun x => velocityDensity k x*g x^2)
  let G := T.indicator b
  have hf : Integrable F := hi.indicator hs
  have hg : Integrable G := hb.indicator ht
  have he : localEnergy k g S * (∫ y in T, b y) =
      ∫ p, F p.1 * G p.2 ∂(volume : Measure R3).prod volume := by
    rw [integral_prod_mul F G]
    unfold F G localEnergy
    rw [integral_indicator hs,integral_indicator ht]
  have h1 (x : R3) : 0 ≤ F x := Set.indicator_nonneg (fun z _ =>
    mul_nonneg (velocityDensityPos k z).le (sq_nonneg _)) _
  have h2 (x : R3) : 0 ≤ G x := Set.indicator_nonneg (fun z _ => hn z) _
  rw [he,ofReal_integral_eq_lintegral_ofReal (hf.mul_prod hg)
    (Eventually.of_forall fun p => mul_nonneg (h1 p.1) (h2 p.2))]
  apply lintegral_congr
  rintro ⟨x,y⟩
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ T
    · simp only [windowTest,F,G,indicator_of_mem hx,indicator_of_mem hy,
        indicator_of_mem (show (x,y) ∈ S ×ˢ T from ⟨hx,hy⟩),
        ← ENNReal.ofReal_mul (mul_nonneg (velocityDensityPos k x).le (hn y))]
      ring_nf
    simp [F,G,windowTest,hy]
  simp [F,G,windowTest,hx]
end P23081
