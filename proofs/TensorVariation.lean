import TupleProduct
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def iidDensity (g : GasState → ℝ) {s : ℕ} (x : GasTuple s) :=
  ∏ i, g (x i)

theorem iidMass (g : GasState → ℝ) (s : ℕ) :
    (∫ x : GasTuple s, iidDensity g x) = (∫ z, g z)^s := by
  change (∫ x : GasTuple s, ∏ i, g (x i) ∂Measure.pi (fun _ => volume)) = _
  rw [integral_fintype_prod_eq_pow g,Fintype.card_fin]

theorem iidInt {g : GasState → ℝ} (hg : Integrable g) (s : ℕ) :
    Integrable (iidDensity g : GasTuple s → ℝ) :=
  Integrable.fintype_prod (f := fun _ : Fin s => g) (fun _ => hg)

theorem tensorVariation {p q : GasState → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hn : ∀ z, 0 ≤ p z) (hm : ∀ z, 0 ≤ q z)
    (hu : (∫ z, p z) = 1) (hv : (∫ z, q z) = 1) (s : ℕ) :
    (∫ x : GasTuple s, |iidDensity p x-iidDensity q x|) ≤ s*∫ z, |p z-q z| := by
  let g := fun z => min (p z) (q z)
  have hg : Integrable g := hp.inf hq
  have ha (z) : 0 ≤ g z := le_min (hn z) (hm z)
  have hb (x : GasTuple s) : |iidDensity p x-iidDensity q x| ≤
      iidDensity p x + iidDensity q x - 2*iidDensity g x := by
    have hl : iidDensity g x ≤ iidDensity p x := Finset.prod_le_prod (fun i _ => ha (x i))
      (fun i _ => min_le_left _ _)
    have hr : iidDensity g x ≤ iidDensity q x := Finset.prod_le_prod (fun i _ => ha (x i))
      (fun i _ => min_le_right _ _)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hi := iidInt hp s
  have hj := iidInt hq s
  have hk := (iidInt hg s).const_mul 2
  have he : (fun z => |p z-q z|) = fun z => p z+q z-2*g z := by
    funext z
    unfold g
    rcases le_total (p z) (q z) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  refine (integral_mono (hi.sub hj).abs ((hi.add hj).sub hk) hb).trans ?_
  rw [integral_sub' (hi.add hj) hk,integral_add' hi hj,integral_const_mul,iidMass,iidMass,iidMass,
    he,integral_sub (f := fun z => p z+q z) (hp.add hq) (hg.const_mul 2),integral_add hp hq,integral_const_mul,
    hu,hv,one_pow]
  have hpos : 0 ≤ ∫ z, g z := integral_nonneg ha
  have hx := one_add_mul_le_pow (show -2 ≤ (∫ z, g z)-1 by linarith [hpos]) s
  rw [show 1 + ((∫ z, g z)-1) = ∫ z, g z by ring] at hx
  linarith
end P23081
