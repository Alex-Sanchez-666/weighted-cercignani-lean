import CollisionPairs
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def symTest (F : PairState → ℝ) (p : PairState) :=
  (F p+F (exchange p))+(F (relabel p)+F (exchange (relabel p)))

theorem invariantIntegral {S : PairState → PairState} (hs : MeasurePreserving S pairLaw pairLaw)
    {F : PairState → ℝ} (hm : Measurable F) :
    (∫ p, F (S p) ∂pairLaw) = ∫ p, F p ∂pairLaw := by
  rw [← integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable,hs.map_eq]

theorem CollisionSymmetry.average (hs : CollisionSymmetry) {F : PairState → ℝ}
    (hm : Measurable F) (hi : Integrable F pairLaw) :
    (∫ p, symTest F p ∂pairLaw) = 4 * ∫ p, F p ∂pairLaw := by
  let G := fun p => F p+F (exchange p)
  have hg : Measurable G := hm.add (hm.comp hs.time.measurable)
  have he : Integrable (fun p => F (exchange p)) pairLaw :=
    (hs.time.integrable_comp hm.aestronglyMeasurable).mpr hi
  have hj : Integrable G pairLaw := hi.add he
  have hk : Integrable (fun p => G (relabel p)) pairLaw :=
    (hs.labels.integrable_comp hg.aestronglyMeasurable).mpr hj
  change (∫ p, G p + G (relabel p) ∂pairLaw) = _
  rw [integral_add hj hk,invariantIntegral hs.labels hg]
  unfold G
  rw [integral_add hi he,invariantIntegral hs.time hm]
  ring
end P23081
