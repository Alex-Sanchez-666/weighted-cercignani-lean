import LogTail
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {γ : ℝ} {ε D : ℝ≥0∞}

lemma small_coefficient (hD : D ≠ ⊤) (he : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ D * (δ+δ) ≤ ε := by
  refine ⟨(D*2+1)⁻¹*ε,ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by finiteness)) he.ne',?_⟩
  rw [← two_mul,← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left' ((mul_le_mul_of_nonneg_right le_self_add (zero_le _)).trans
    (ENNReal.mul_inv_le_one (D*2+1)))

theorem AngularFamily.log_absorb (a : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) (he : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f →
    centerTail (rawK d b γ) f R ≤ C * diss (coupled γ b) f + ε * normCost f (wt (rawA d b γ)) := by
  obtain ⟨D,hD,N,R₀,hR₀,hh⟩ := a.log_tail hA hK
  obtain ⟨δ,hδ,hδ'⟩ := small_coefficient hD he
  obtain ⟨r,_,K,hK',hk⟩ := a.tail_absorb hA hδ
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((broad_decay d N).eventually (gt_mem_nhds hδ))
  refine ⟨max R₀ (max (8*r) s),le_max_of_le_left hR₀,D*(1+K),by finiteness,?_⟩
  intro R hR H₀ f hf
  obtain ⟨h₁,h₂,h₃⟩ := (max_le_iff.mp hR).imp_right max_le_iff.mp
  have ht := (tail_mono (by linarith : r ≤ R/8) _ _).trans (hk hf)
  refine (hh R h₁ hf).trans ((mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl ht) (mul_le_mul_of_nonneg_right (le_of_lt (hs R h₃)) (zero_le _)))
    (zero_le _)).trans ?_)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ' (zero_le _)))
  exact le_of_eq (by ring)

theorem AngularFamily.center_tail (a : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f →
    centerTail (rawK d b γ) f R ≤ C * (diss (coupled γ b) f + ∫⁻ v, devSq f v) := by
  obtain ⟨R,hR,K,hK',hk⟩ := a.log_absorb hA hK zero_lt_one
  obtain ⟨D,hD,S,_,hd⟩ := a.a_tail hA
  refine ⟨R,hR,K+D,by finiteness,?_⟩
  intro H₀ f hf
  have hh := hk R le_rfl hf
  rw [one_mul] at hh
  refine hh.trans ?_
  rw [add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left le_self_add (zero_le _))
  refine (hd hf).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (zero_le _))
  rw [coreFn,lintegral_indicator (coreMeasSet S)]
  exact setLIntegral_le_lintegral _ _

end P23081.V3

