import FixedLocal
import CartesianVolume
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

noncomputable def spinZ : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.ofSurjective
    ({ toFun := fun x => cart3 (-x 1,x 0,x 2)
       map_add' := by
         intro x y
         ext i
         fin_cases i <;> simp [cart3,add_comm]
       map_smul' := by
         intro c x
         ext i
         fin_cases i <;> simp [cart3,add_comm]
       norm_map' := by
         intro x
         apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
         simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,cart3,add_comm] } : R3 →ₗᵢ[ℝ] R3)
    (by
      intro x
      refine ⟨cart3 (x 1,-x 0,x 2),?_⟩
      change cart3 (-(-x 0),x 1,x 2) = x
      ext i
      fin_cases i <;> simp [cart3,add_comm])

noncomputable def spinX : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.ofSurjective
    ({ toFun := fun x => cart3 (x 0,-x 2,x 1)
       map_add' := by
         intro x y
         ext i
         fin_cases i <;> simp [cart3,add_comm]
       map_smul' := by
         intro c x
         ext i
         fin_cases i <;> simp [cart3,add_comm]
       norm_map' := by
         intro x
         apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
         simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,cart3,add_assoc,add_comm,add_left_comm] } : R3 →ₗᵢ[ℝ] R3)
    (by
      intro x
      refine ⟨cart3 (x 0,x 2,-x 1),?_⟩
      change cart3 (x 0,-(-x 1),x 2) = x
      ext i
      fin_cases i <;> simp [cart3,add_comm])

theorem spinZApply (x : R3) : spinZ x = cart3 (-x 1,x 0,x 2) := rfl
theorem spinXApply (x : R3) : spinX x = cart3 (x 0,-x 2,x 1) := rfl
end P23081
