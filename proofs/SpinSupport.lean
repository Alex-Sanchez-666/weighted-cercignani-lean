import SpinKernel
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

variable {A : VelocityMap}

theorem Mixes.kernelContinuous (ha : Mixes A) {ρ : R3 → ℝ} (hr : Continuous ρ) :
    Continuous (fun p : (R3 × R3) × R3 => ha.kernel ρ p.1.1 p.1.2 p.2) := by
  have hm : Continuous ha.partner.symm := ha.partner.symm.toLinearMap.continuous_of_finiteDimensional
  have hn := A.continuous_of_finiteDimensional
  unfold Mixes.kernel
  fun_prop

theorem Mixes.kernelSupport (ha : Mixes A) {ρ : R3 → ℝ} (hr : HasCompactSupport ρ)
    {S V : Set R3} (hs : IsCompact S) (hv : IsCompact V) :
    ∃ W : Set R3, IsCompact W ∧ ∀ x ∈ S, ∀ v ∈ V, ∀ w ∉ W, ha.kernel ρ x v w = 0 := by
  let H := fun p : (R3 × R3) × R3 => A p.1.1 + p.1.2 + ha.partner p.2
  have hm : Continuous ha.partner := ha.partner.toLinearMap.continuous_of_finiteDimensional
  have hn := A.continuous_of_finiteDimensional
  have hc : Continuous H := by unfold H; fun_prop
  refine ⟨H '' ((S ×ˢ V) ×ˢ tsupport ρ),((hs.prod hv).prod hr).image hc,?_⟩
  intro x hx v hv' w hw
  unfold Mixes.kernel
  by_cases he : ρ (ha.partner.symm (w - (A x+v))) = 0
  · rw [he,mul_zero]
  apply False.elim
  apply hw
  refine ⟨((x,v),ha.partner.symm (w - (A x+v))),⟨⟨hx,hv'⟩,subset_tsupport ρ he⟩,?_⟩
  simp [H]

theorem chainAt (A B : VelocityMap) (x y w : R3) :
    spinAt B (spinAt A x y) (y+w) = spinAt (B.comp A) x y + (w-B w) := by
  simp only [spinAt,LinearMap.comp_apply,add_sub_add_left_eq_sub,map_sub]
  abel

theorem Mixes.chainSmooth {B : VelocityMap} (ha : Mixes (B.comp A))
    {ρ : R3 → ℝ} (hr : Measurable ρ) (hg : Measurable g) (x w : R3) :
    (∫ y, ρ y * g (spinAt B (spinAt A x y) (y+w))) =
      ∫ z, ha.kernel ρ x (w-B w) z * g z := by
  simp_rw [chainAt]
  exact ha.smooth hr hg x (w-B w)
end P23081
