import IsotropicComparison
open MeasureTheory Real Set Filter
open scoped NNReal ContDiff
namespace P23081

noncomputable def angularMinimum (K : Kernel) (x y z : R3) :=
  min (symAngular K (arccos (inner ℝ x z))) (symAngular K (arccos (inner ℝ y z)))

def CutoffRegime (K : Kernel) : Prop :=
  K.γ ≤ 1 ∧ IntegrableOn (folded K.b) (Ioc 0 (π/2)) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
      b ≤ ∫ z, angularMinimum K x y z ∂surface

theorem cutoffOverlap {K : Kernel} (hk : CutoffRegime K) :
    ∃ b : ℝ, 0 < b ∧ OverlapLower (scatterRate K) b := by
  obtain ⟨b,hb,he⟩ := hk.2.2
  refine ⟨b,hb,fun x y hx hy => ?_⟩
  have hh := he x y hx hy
  have hi : Integrable (angularMinimum K x y) surface := by
    by_contra hn
    rw [integral_undef hn] at hh
    exact hb.not_ge hh
  have hn (z) : 0 ≤ angularMinimum K x y z :=
    le_min (le_max_right _ _) (le_max_right _ _)
  refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  apply lintegral_congr
  intro z
  exact ENNReal.ofReal_min _ _

theorem cutoffSpectral {K : Kernel} (hk : CutoffRegime K)
    (hs : Spectral (isotropicKernel K) K.γ) : Spectral K K.γ := by
  obtain ⟨b,hb,ho⟩ := cutoffOverlap hk
  exact spectralOfIsotropic hb ho hs

theorem cutoffThreshold {K : Kernel} {q m L : ℝ} (hk : CutoffRegime K)
    (hs : Spectral (isotropicKernel K) K.γ) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) :
    (∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p →
      c * E q p ≤ sphereD K (fun x => M x*p x)) ↔ q ≤ K.γ := by
  have ht := physicalThreshold (q := q) (cutoffGrowth K hk.2.1) le_rfl
    (by simpa using cutoffSpectral hk hs) hm hm' hl
  rw [add_zero] at ht
  have he (p) (hp : RatioClass m L p) :
      sphereD K (fun x => M x*p x) = D K (fun x => M x*p x) :=
    sphereDEq K ((show Measurable M by unfold M gaussian; fun_prop).mul hp.smooth.continuous.measurable)
  rw [← ht]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun p hp hv => (h p hp hv).trans_eq (he p hp)⟩
  rintro ⟨c,hc,h⟩
  exact ⟨c,hc,fun p hp hv => (h p hp hv).trans_eq (he p hp).symm⟩
end P23081
