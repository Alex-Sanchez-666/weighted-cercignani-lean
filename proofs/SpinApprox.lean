import SpinResidual
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

variable {ρ : R3 → ℝ}

noncomputable def spinApprox (ρ g : R3 → ℝ) (x : R3) :=
  mixesPlusPlus.average ρ g (x,0) + mixesMinusPlus.average ρ g (x,0) +
    mixesMinus.average ρ g (x,0) - 2*mixesZero.average ρ g (x,0)

theorem Mixes.averageAtZero {A : VelocityMap} (ha : Mixes A) (hr : Continuous ρ)
    (hg : Continuous g) (x : R3) :
    ha.average ρ g (x,0) = ∫ y, ρ y*g (spinAt A x y) := by
  simpa only [Mixes.average,add_zero] using (ha.smooth hr.measurable hg.measurable x 0).symm

theorem weightedPartner (hr : Continuous ρ) (ht : HasCompactSupport ρ) {F : R3 → ℝ}
    (hf : Continuous F) : Integrable (fun y => ρ y * F y) :=
  (hr.mul hf).integrable_of_hasCompactSupport (ht.mul_right)

theorem spinApproxError (hr : Continuous ρ) (ht : HasCompactSupport ρ)
    (hu : (∫ y, ρ y) = 1) (hg : Continuous g) (x : R3) :
    spinApprox ρ g x - g x = ∫ y, ρ y * spinResidual g (x,y) := by
  have hi (A : VelocityMap) : Integrable (fun y => ρ y*g (spinAt A x y)) := by
    have := A.continuous_of_finiteDimensional
    apply weightedPartner hr ht
    unfold spinAt
    fun_prop
  have he (y : R3) : spinResidual g (x,y) =
      g (spinAt ((spinPlus spinX).comp (spinPlus spinZ)) x y) +
      g (spinAt ((spinMinus spinX).comp (spinPlus spinZ)) x y) +
      g (spinAt (spinMinus spinZ) x y) - 2*g (spinAt 0 x y) - g x := by
    have hh := chainIdentity g x y (y+0)
    rw [chainAt,chainAt,map_zero,map_zero,sub_zero,add_zero,add_zero,add_zero] at hh
    change fixedJump spinZ g (x,y) + fixedJump spinX g (spinAt (spinPlus spinZ) x y,y) = _
    rw [show spinAt 0 x y = y by simp [spinAt]]
    linarith
  have hj := weightedPartner hr ht (continuous_const (y := g x))
  simp_rw [he,mul_sub,mul_add,show ∀ y, ρ y*(2*g (spinAt 0 x y)) = 2*(ρ y*g (spinAt 0 x y))
    from fun y => by ring]
  have hadd {u v : R3 → ℝ} (a : Integrable u) (b : Integrable v) : Integrable (fun y => u y + v y) := a.add b
  rw [integral_sub ((hadd (hadd (hi _) (hi _)) (hi _)).sub' ((hi _).const_mul 2)) hj,
    integral_sub (hadd (hadd (hi _) (hi _)) (hi _)) ((hi _).const_mul 2),
    integral_add (hadd (hi _) (hi _)) (hi _),integral_add (hi _) (hi _),
    integral_const_mul,integral_mul_const,hu,one_mul]
  simp only [spinApprox,Mixes.averageAtZero _ hr hg]
end P23081
