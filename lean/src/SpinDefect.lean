import DoubleSpin
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped NNReal
variable {K : Kernel} {S : Set SpinDomain}

theorem fixedContinuous (hc : Continuous g) (L : R3 ≃ₗᵢ[ℝ] R3) :
    Continuous (fixedJump L g) := by unfold fixedJump afterPlus afterMinus; fun_prop

theorem fixedLocalReal (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (hs : IsCompact S) (hd : ∀ p ∈ S, p.1 ≠ p.2) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : R3 ≃ₗᵢ[ℝ] R3, ∀ g : R3 → ℝ, ∀ {C : ℝ≥0},
      LipschitzWith C g → ∀ a : Coeff,
      (∫ p in S, fixedJump L (g-mode a) p ^ 2) ≤ B * quadraticForm K g := by
  obtain ⟨c,hc,h⟩ := fixedLocal hk hs hd
  refine ⟨4/c,by positivity,?_⟩
  intro L g C hl a
  have he (p : SpinDomain) : fixedJump L (g-mode a) p = fixedJump L g p := by
    let u := p.1-p.2
    let m := (1/2:ℝ) • (p.1+p.2)
    have hh := modePairInvariant a m ((1/2:ℝ) • L u) ((1/2:ℝ) • u)
      (by rw [norm_smul,norm_smul,L.norm_map])
    rw [show m + (1/2:ℝ) • u = p.1 by unfold m u; module,
      show m - (1/2:ℝ) • u = p.2 by unfold m u; module,
      show m + (1/2:ℝ) • L u = afterPlus (p,L u) by unfold m afterPlus; module,
      show m - (1/2:ℝ) • L u = afterMinus (p,L u) by unfold m afterMinus; module] at hh
    unfold u at hh
    simp only [fixedJump,Pi.sub_apply]
    linarith only [hh]
  simp_rw [he]
  have hi := ((fixedContinuous hl.continuous L).pow 2).continuousOn.integrableOn_compact
    (μ := (volume : Measure R3).prod volume) hs
  have hh := ENNReal.toReal_mono (by finiteness) (h L g hl)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (formNonneg _ _)] at hh
  norm_num at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c]
  exact hh
end P23081
