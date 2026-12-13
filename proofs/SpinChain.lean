import CollisionMixing
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

noncomputable def spinAt (A : VelocityMap) (x y : R3) := y + A (x-y)

theorem fixedAt (L : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℝ) (x y : R3) :
    fixedJump L g (x,y) =
      g (spinAt (spinPlus L) x y) + g (spinAt (spinMinus L) x y) - g x - g y := by
  simp only [fixedJump,afterPlus,afterMinus,spinAt,spinPlusApply,spinMinusApply]
  congr 3 <;> congr 1 <;> module

theorem chainIdentity (g : R3 → ℝ) (x y z : R3) :
    g x = g (spinAt (spinPlus spinX) (spinAt (spinPlus spinZ) x y) z) +
      g (spinAt (spinMinus spinX) (spinAt (spinPlus spinZ) x y) z) +
      g (spinAt (spinMinus spinZ) x y) - g y - g z -
      fixedJump spinZ g (x,y) - fixedJump spinX g (spinAt (spinPlus spinZ) x y,z) := by
  rw [fixedAt,fixedAt]
  ring

theorem spinTranslate (A : VelocityMap) (x y u v : R3) :
    spinAt A (x+u) (y+v) = spinAt A x y + spinAt A u v := by
  unfold spinAt
  rw [add_sub_add_comm,map_add]
  abel

theorem Mixes.translate {A : VelocityMap} (h : Mixes A) :
    ∃ D : VelocityMap, ∀ x y u, spinAt A (x+u) (y+D u) = spinAt A x y := by
  obtain ⟨D,hD⟩ := h.shift
  refine ⟨D,fun x y u => ?_⟩
  rw [spinTranslate,show spinAt A u (D u) = 0 by
    unfold spinAt; rw [map_sub,← hD u]; abel,add_zero]

theorem Mixes.chainTranslate {A B : VelocityMap} (h : Mixes (B.comp A)) :
    ∃ D : VelocityMap, ∀ x y z u,
      spinAt B (spinAt A (x+u) (y+D u)) (z+D u) = spinAt B (spinAt A x y) z := by
  obtain ⟨D,hD⟩ := h.translate
  refine ⟨D,fun x y z u => ?_⟩
  have hh := hD 0 0 u
  simp only [zero_add,spinAt,LinearMap.comp_apply,sub_self,map_zero] at hh
  rw [spinTranslate,spinTranslate,show spinAt B (spinAt A u (D u)) (D u) = 0 by
    simpa only [spinAt,add_sub_cancel_left] using hh,add_zero]
end P23081
