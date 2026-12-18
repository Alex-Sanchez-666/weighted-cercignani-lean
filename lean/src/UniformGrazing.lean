import WeakBelts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ γ Γ ν ν₀ δ : ℝ} {f : Density d}

def diffusionFactor (d : ℕ) (Γ : ℝ) :=
  area d * 4 * ENNReal.ofReal (2^Γ) * 2

lemma diffusionFactor_fin (d : ℕ) (Γ : ℝ) : diffusionFactor d Γ ≠ ⊤ := by
  have := area_fin d; unfold diffusionFactor; finiteness

lemma diffusionFactor_pos (hd : 2 ≤ d) (Γ : ℝ) : 0 < diffusionFactor d Γ := by
  have := area_pos hd; unfold diffusionFactor; positivity

theorem landau_belts (h : Gas H₀ f) (hg : γ ∈ Icc 0 Γ) :
    GrazingBound γ 2 f (diffusionFactor d Γ * landau γ f) := by
  intro S hs
  have h₁ := (diffusionFactor_pos h.dim Γ).ne'
  have h₂ := diffusionFactor_fin d Γ
  rw [landau,ENNReal.mul_iInf_of_ne h₁ h₂]
  refine le_iInf fun H => ?_
  rw [ENNReal.mul_iInf_of_ne h₁ h₂]
  refine le_iInf fun hh => ?_
  refine (weak_belts h.dim (rootPair_meas h.meas) h.pair_local hh hg S hs).trans ?_
  rw [diffusionFactor,mul_assoc _ 2,mul_comm 2 (landCost _ _ / _),
    ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

def grazingD (γ ν δ : ℝ) (f : Density d) :=
  if ν < 2 then diss (product γ (grazingLaw d ν δ)) f else landau γ f

theorem uniform (hd : 2 ≤ d) (H₀ Γ : ℝ) (hp : 0 < ν₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {γ ν δ : ℝ} {f : Density d}, Gas H₀ f →
      γ ∈ Icc 0 Γ → ν ∈ Icc ν₀ 2 → 2 ≤ γ+ν → δ ∈ Ioc 0 1 →
      entropy (bracket (γ+ν-2)) f ≤ C * grazingD γ ν δ f := by
  obtain ⟨C,hC,hc⟩ := belt_entropy hd H₀ Γ hp
  have he := diffusionFactor_fin d Γ
  refine ⟨C*(8+diffusionFactor d Γ),by finiteness,?_⟩
  intro γ ν δ f hf hg hn hh hδ
  have hv := hp.le.trans hn.1
  rw [mul_assoc]
  apply hc (γ:=γ) (ν:=ν) _ hn.1
  refine ⟨hf,hg,⟨hv,hn.2⟩,hh,?_⟩
  intro S hs
  unfold grazingD
  rcases hn.2.eq_or_lt with h|h
  · subst ν
    rw [if_neg (lt_irrefl _)]
    exact (landau_belts hf hg S hs).trans (mul_le_mul_of_nonneg_right le_add_self (zero_le _))
  rw [if_pos h]
  exact (grazing_boltzmann hd hv h hδ γ hf.meas hf.pos S hs).trans
    (mul_le_mul_of_nonneg_right le_self_add (zero_le _))

end P23081.V3

