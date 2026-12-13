import PowerAngle
open MeasureTheory Real Set Filter
open scoped NNReal ContDiff
namespace P23081
variable {K J : Kernel} {b k ν : ℝ}

theorem angularDomination (hγ : J.γ = K.γ)
    (ha : ∀ t ∈ Ioc 0 (π/2), b*folded J.b t ≤ folded K.b t)
    {g : R3 → ℝ} {C : ℝ≥0} (hl : LipschitzWith C g) :
    b*quadraticForm J g ≤ quadraticForm K g := by
  rw [← formDensityIntegral,← formDensityIntegral,← integral_const_mul]
  apply integral_mono_ae ((formDensityInt J hl).const_mul _) (formDensityInt K hl)
  filter_upwards [ae_angle] with z hz
  simp only [formDensity,weight,hγ,abs_of_nonneg (folded_pos J hz),abs_of_nonneg (folded_pos K hz)]
  rw [← mul_assoc b,mul_left_comm b]
  have := Mpos z.1.1
  have := Mpos z.1.2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha _ hz) (by positivity))
    (by positivity)

theorem spectralDomination (hγ : J.γ = K.γ) (hb : 0 < b)
    (ha : ∀ t ∈ Ioc 0 (π/2), b*folded J.b t ≤ folded K.b t)
    (hs : Spectral J k) : Spectral K k := by
  obtain ⟨c,hc,hg⟩ := hs
  refine ⟨b*c,by positivity,?_⟩
  intro g hm ht
  obtain ⟨a,he⟩ := hg g hm ht
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ht hm (by simp)
  refine ⟨a,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he hb.le).trans (angularDomination hγ ha hC)

structure GrazingRegime (K : Kernel) (ν : ℝ) : Prop where
  positive : 0 < ν
  belowTwo : ν < 2
  lower : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ioc 0 (π/2), c*t^(-1-ν) ≤ folded K.b t
  upper : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 (π/2), folded K.b t ≤ C*t^(-1-ν)

theorem GrazingRegime.spectralIff (h : GrazingRegime K ν) (k : ℝ) :
    Spectral K k ↔ Spectral (powerKernel K.γ ν K.soft h.belowTwo) k := by
  constructor
  · obtain ⟨C,hC,hu⟩ := h.upper
    refine spectralDomination (b := C⁻¹) (J := K) (K := powerKernel K.γ ν K.soft h.belowTwo) rfl (by positivity) ?_
    intro t ht
    change C⁻¹*folded K.b t ≤ folded (singularAngle ν) t
    rw [singularFold ν ht,inv_mul_le_iff₀ hC]
    exact hu t ht
  obtain ⟨c,hc,hl⟩ := h.lower
  refine spectralDomination (K := K) (J := powerKernel K.γ ν K.soft h.belowTwo) rfl hc ?_
  intro t ht
  change c*folded (singularAngle ν) t ≤ folded K.b t
  rw [singularFold ν ht]
  exact hl t ht

theorem GrazingRegime.growth (h : GrazingRegime K ν) : AngularGrowth K ν := by
  obtain ⟨C,hC,hu⟩ := h.upper
  exact grazingGrowth K h.positive h.belowTwo hC hu
end P23081
