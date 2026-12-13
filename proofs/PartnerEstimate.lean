import PartnerSquare
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped NNReal
variable {ρ : R3 → ℝ} {K : Kernel} {S : Set R3}

theorem PartnerWeight.estimate (h : PartnerWeight ρ)
    (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (hs : IsCompact S) (hd : Disjoint S (tsupport ρ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : R3 → ℝ, ∀ {C : ℝ≥0}, LipschitzWith C g → ∀ a : Coeff,
      (∫ x in S, (spinApprox ρ (g-mode a) x - (g-mode a) x)^2) ≤ B * quadraticForm K g := by
  have ht : IsCompact (tsupport ρ) := h.compact
  obtain ⟨b,hb,he⟩ := spinResidualBound hk (hs.prod ht)
    (fun p hp hxy => Set.disjoint_left.mp hd hp.1 (hxy.symm ▸ hp.2))
  obtain ⟨D,hD⟩ := h.compact.exists_bound_of_continuous h.cont
  have hh (y : R3) : ρ y ≤ |D|+1 := by
    have hv := hD y
    rw [Real.norm_eq_abs] at hv
    linarith [le_abs_self (ρ y),le_abs_self D]
  refine ⟨(|D|+1)*b,by positivity,?_⟩
  intro g C hl a
  have hc : Continuous (g-mode a) := hl.continuous.sub (modeCont a)
  have hi := ((residualContinuous hc).pow 2).continuousOn.integrableOn_compact
    (μ := (volume : Measure R3).prod volume) (hs.prod ht)
  have hu := he g hl a
  change (∫ p in S ×ˢ tsupport ρ, spinResidual (g-mode a) p ^ 2
    ∂(volume : Measure R3).prod volume) ≤ _ at hu
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi hu
  rw [integral_prod _ hi] at hu
  have hd' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |D|+1)
  rw [← integral_const_mul,← mul_assoc] at hd'
  exact le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (hi.integral_prod_left.const_mul _) (Eventually.of_forall fun x => h.square hc x hh)) hd'
end P23081
