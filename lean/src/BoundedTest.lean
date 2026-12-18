import OrderedTest
open MeasureTheory Real Set Filter
namespace P23081
variable {X : Type*} [MeasureSpace X] {p u a : X → ℝ}

theorem unitTestInt (hi : Integrable p) (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    Integrable (fun x => p x*a x) := by
  refine hi.abs.mono' (hi.aestronglyMeasurable.mul ha.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

theorem unitTestError (hi : Integrable p) (hj : Integrable u)
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    |(∫ x, p x*a x) - ∫ x, u x*a x| ≤ ∫ x, |p x-u x| := by
  rw [← integral_sub (unitTestInt hi ha hb) (unitTestInt hj ha hb)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((unitTestInt hi ha hb).sub (unitTestInt hj ha hb)).abs (hi.sub hj).abs ?_)
  intro x
  simp only [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

theorem unitTestMean (hi : Integrable u) (hn : ∀ x, 0 ≤ u x) (hm : (∫ x, u x) = 1)
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) : |∫ x, u x*a x| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ((integral_mono (unitTestInt hi ha hb).abs hi ?_).trans_eq hm)
  intro x
  simp only [abs_mul,abs_of_nonneg (hn x)]
  exact mul_le_of_le_one_right (hn x) (hb x)

noncomputable def pairScore (a : GasState → ℝ) (x : GasTuple 2) := a (x 0)*a (x 1)

theorem pairScoreMean (f : GasField) (t : ℝ) (a : GasState → ℝ) :
    (∫ x, tupleDensity f t x*pairScore a x) = (∫ z, gasSection f t z*a z)^2 := by
  let g := fun z => gasSection f t z*a z
  have he (x : GasTuple 2) : tupleDensity f t x*pairScore a x = ∏ i, g (x i) := by
    simp [tupleDensity,pairScore,Fin.prod_univ_two,g]
    ring
  simp_rw [he]
  change (∫ x : GasTuple 2, ∏ i, g (x i) ∂Measure.pi (fun _ => volume)) = _
  rw [integral_fintype_prod_eq_pow g,Fintype.card_fin]
end P23081
