import DensityVariation
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {u : GasState → ℝ}
theorem iidNonneg (hu : ∀ z, 0 ≤ u z) (x : GasTuple s) : 0 ≤ iidDensity u x :=
  Finset.prod_nonneg fun _ _ => hu _

theorem iidLaw (hu : ∀ z, 0 ≤ u z) (hi : Integrable u) (n : ℕ) :
    sample (profileLaw u) n = densityLaw volume (iidDensity u : GasTuple n → ℝ) := by
  have hj : Integrable (iidDensity u : GasTuple n → ℝ) (sample volume n) := iidInt hi n
  haveI : IsFiniteMeasure (profileLaw u) := by
    constructor
    rw [profileLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hu)]
    exact ENNReal.ofReal_lt_top
  change _ = (sample volume n).withDensity (fun x => ENNReal.ofReal (iidDensity u x))
  apply Measure.pi_eq
  intro a ha
  rw [withDensity_apply _ (MeasurableSet.univ_pi ha),
    ← ofReal_integral_eq_lintegral_ofReal hj.integrableOn (Eventually.of_forall (iidNonneg hu))]
  unfold sample iidDensity
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun _ : Fin n => u),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg hu)]
  apply Finset.prod_congr rfl
  intro i _
  rw [profileLaw,withDensity_apply _ (ha i),← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Eventually.of_forall hu)]

noncomputable def normalizedOne (q : GasState → ℝ) (z : GasState) := q z/(∫ y, q y)

theorem pooledVariation {p : GasTuple s → ℝ} {q : GasState → ℝ} {η : ℝ}
    (hu : ∀ z, 0 ≤ u z) (hi : Integrable u) (hm : (∫ z, u z) = 1)
    (hp : ∀ x, 0 ≤ p x) (hj : Integrable p) (he : (∫ x, |p x-iidDensity u x|) ≤ η)
    (hq : ∀ z, 0 ≤ q z) (hk : Integrable q) (hf : (∫ z, |q z-u z|) ≤ η)
    (hs : η ≤ 1/2) {E : Set (GasTuple s)} (hE : MeasurableSet E) :
    |(pooledTuple p).real E - (sample (profileLaw (normalizedOne q)) s).real E| ≤
      2*η+s*(2*η) := by
  have hx := densityMassError hk hi hm hf
  have hpos : 0 < ∫ z, q z := by linarith [(abs_le.mp hx).1]
  have hn (z) : 0 ≤ normalizedOne q z := div_nonneg (hq _) hpos.le
  have hv : Integrable (normalizedOne q) := hk.div_const _
  have hw : (∫ z, normalizedOne q z) = 1 := by
    unfold normalizedOne
    rw [integral_div,div_self hpos.ne']
  have ha : (∫ x : GasTuple s, iidDensity u x) = 1 := by rw [iidMass,hm,one_pow]
  have hb := normalizedVariation hp hj (iidInt hi s) ha he hs
  have hc := normalizedVariation hq hk hi hm hf hs
  have hd := tensorVariation hv hi hn hu hw hm s
  have ht := densityVariation (fun x => div_nonneg (hp x) (integral_nonneg (μ := volume) hp))
    (hj.div_const _) (iidNonneg hu) (iidInt hi s) hE
  have hr := densityVariation (iidNonneg hn) (iidInt hv s) (iidNonneg hu) (iidInt hi s) hE
  rw [iidLaw hn hv]
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add (ht.trans hb)
    (hr.trans (hd.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s)))))
end P23081
