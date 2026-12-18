import CollisionSpins
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

abbrev VelocityMap := R3 →ₗ[ℝ] R3

noncomputable def spinPlus (L : R3 ≃ₗᵢ[ℝ] R3) : VelocityMap :=
  (1/2:ℝ) • (LinearMap.id + L.toLinearEquiv.toLinearMap)

noncomputable def spinMinus (L : R3 ≃ₗᵢ[ℝ] R3) : VelocityMap :=
  (1/2:ℝ) • (LinearMap.id - L.toLinearEquiv.toLinearMap)

theorem spinPlusApply (L : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    spinPlus L x = (1/2:ℝ) • (x+L x) := rfl

theorem spinMinusApply (L : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    spinMinus L x = (1/2:ℝ) • (x-L x) := rfl

def Mixes (A : VelocityMap) : Prop := ∀ x, A x = x → x = 0

theorem Mixes.shift {A : VelocityMap} (h : Mixes A) :
    ∃ D : VelocityMap, ∀ x, A x + (D x - A (D x)) = 0 := by
  let B : VelocityMap := LinearMap.id - A
  have hi : Function.Injective B := by
    intro x y he
    have hh : B (x-y) = 0 := by rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (h _ (sub_eq_zero.mp hh).symm)
  let E := LinearEquiv.ofBijective B ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨E.symm.toLinearMap.comp (-A),?_⟩
  intro x
  change A x + E (E.symm (-(A x))) = 0
  rw [E.apply_symm_apply,add_neg_cancel]

theorem mixesMinus : Mixes (spinMinus spinZ) := by
  intro x hx
  rw [spinMinusApply,spinZApply] at hx
  have he := fun i : Fin 3 => congrArg (fun y : R3 => y i) hx
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  simp [cart3] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

theorem mixesPlusPlus : Mixes ((spinPlus spinX).comp (spinPlus spinZ)) := by
  intro x hx
  rw [LinearMap.comp_apply,spinPlusApply,spinPlusApply,spinZApply,spinXApply] at hx
  have he := fun i : Fin 3 => congrArg (fun y : R3 => y i) hx
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  simp [cart3] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

theorem mixesMinusPlus : Mixes ((spinMinus spinX).comp (spinPlus spinZ)) := by
  intro x hx
  rw [LinearMap.comp_apply,spinMinusApply,spinPlusApply,spinZApply,spinXApply] at hx
  have he := fun i : Fin 3 => congrArg (fun y : R3 => y i) hx
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  simp [cart3] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith
end P23081
