import CollisionDirection
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped NNReal

theorem isotropicZeroJump (K : Kernel) (g : R3 → ℝ) (z : SpherePhase)
    (he : sphereKernel (isotropicKernel K) (formPair (isotropicKernel K) g) z = 0) :
    pairJump g z.2 z.1 = 0 := by
  rcases z with ⟨⟨x,y⟩,n⟩
  by_cases h : x = y
  · subst y; exact jumpDiagonal g n x
  have h1 := Mpos x
  have h2 := Mpos y
  have h3 := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  change 1/4 * (M x*M y*‖x-y‖^K.γ * ((pairJump g n (x,y))^2/4)) = 0 at he
  by_contra hn
  have hh : pairJump g n (x,y) ≠ 0 := hn
  exact (ne_of_gt (by positivity)) he

theorem isotropicNull (K : Kernel) (hc : Continuous g)
    (hi : Integrable (sphereKernel (isotropicKernel K) (formPair (isotropicKernel K) g)) sphereBase)
    (he : sphereQ (isotropicKernel K) g = 0) : ∃ a : Coeff, g = mode a := by
  have hn : 0 ≤ᵐ[sphereBase] sphereKernel (isotropicKernel K) (formPair (isotropicKernel K) g) := by
    filter_upwards with z
    change (0:ℝ) ≤ 1/4 * (M z.1.1*M z.1.2*‖z.1.1-z.1.2‖^K.γ * ((pairJump g z.2 z.1)^2/4))
    have := Mpos z.1.1
    have := Mpos z.1.2
    positivity
  have hj := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
  exact (jumpInvariant hc (hj.mono fun z hz => isotropicZeroJump K g z hz)).classify hc

theorem isotropicNullForm (K : Kernel) {C : ℝ≥0} (hl : LipschitzWith C g)
    (he : quadraticForm (isotropicKernel K) g = 0) : ∃ a : Coeff, g = mode a := by
  exact isotropicNull K hl.continuous (sphereQInt _ hl)
    ((sphereQEq _ hl.continuous.measurable).trans he)
end P23081
