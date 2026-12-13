import SpinDefect
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped NNReal
variable {K : Kernel} {S : Set SpinDomain}

noncomputable def spinResidual (g : R3 → ℝ) (p : SpinDomain) :=
  fixedJump spinZ g p + fixedJump spinX g (doubleMap p)

theorem residualContinuous (hc : Continuous g) : Continuous (spinResidual g) :=
  (fixedContinuous hc spinZ).add ((fixedContinuous hc spinX).comp
    doubleMap.continuous_of_finiteDimensional)

theorem spinResidualBound (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (hs : IsCompact S) (hd : ∀ p ∈ S, p.1 ≠ p.2) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : R3 → ℝ, ∀ {C : ℝ≥0}, LipschitzWith C g → ∀ a : Coeff,
      (∫ p in S, spinResidual (g-mode a) p ^ 2) ≤ B * quadraticForm K g := by
  obtain ⟨b,hb,h⟩ := fixedLocalReal hk hs hd
  obtain ⟨c,hc,h'⟩ := fixedLocalReal hk (hs.image doubleMap.continuous_of_finiteDimensional)
    (by rintro _ ⟨p,hp,rfl⟩; exact doubleOff (hd p hp))
  have hj : 0 ≤ doubleJac := abs_nonneg _
  refine ⟨2*(b+doubleJac*c),by positivity,?_⟩
  intro g C hl a
  let f := g-mode a
  have hf : Continuous f := hl.continuous.sub (modeCont a)
  have hu := ((fixedContinuous hf spinZ).pow 2).continuousOn.integrableOn_compact (μ := volume) hs
  have hv := (((fixedContinuous hf spinX).comp doubleMap.continuous_of_finiteDimensional).pow 2
    ).continuousOn.integrableOn_compact (μ := volume) hs
  have ht := ((residualContinuous hf).pow 2).continuousOn.integrableOn_compact (μ := volume) hs
  have hh := doubleIntegral hs ((fixedContinuous hf spinX).pow 2)
  calc
    _ ≤ ∫ p in S, 2*((fixedJump spinZ f p)^2+(fixedJump spinX f (doubleMap p))^2) := by
      apply integral_mono ht ((hu.add hv).const_mul 2)
      intro p
      change (fixedJump spinZ f p + fixedJump spinX f (doubleMap p))^2 ≤
        2*((fixedJump spinZ f p)^2+(fixedJump spinX f (doubleMap p))^2)
      nlinarith [sq_nonneg (fixedJump spinZ f p - fixedJump spinX f (doubleMap p))]
    _ ≤ _ := by
      simp only [Function.comp_apply] at hv
      rw [integral_const_mul,integral_add hu hv,hh]
      unfold f
      linarith only [h spinZ g hl a,mul_le_mul_of_nonneg_left (h' spinX g hl a) hj]
end P23081
