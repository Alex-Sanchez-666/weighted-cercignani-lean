import BeltAtArc
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

theorem grazing_belts (hd : 2 ≤ d) (hv : 0 ≤ ν) (hn : ν < 2)
    (hδ : δ ∈ Ioc 0 1) (γ : ℝ) (hF : Measurable F) :
    BeltBound γ ν F (8 * dirForm (product γ (grazingLaw d ν δ)) F) := by
  haveI : NeZero d := ⟨by omega⟩
  intro S hs
  have hb := grazing_meas d ν δ
  rw [dirForm_polar ((hs.family hd ν).coupled_meas γ) hF,
    dirForm_polar (product_meas hb γ) hF,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro r
  have hz := hF.comp (state_cont_right v r.val).measurable
  have ht := hs.small r.val r.property
  dsimp only
  change form (rate (product γ (belt d ν (S r.val))) r.val) (F ∘ state v r.val) ≤ _
  rw [belt_form_eq ν γ r.property ht hz]
  refine (mul_le_mul_of_nonneg_left (belt_form hd hz hv hn hδ ht) (zero_le _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((product_dominates γ (grazingLaw d ν δ)).form
    (foldB_meas hb) r hz) (zero_le _)

def GrazingBound (γ ν : ℝ) (f : Density d) (D : ℝ≥0∞) :=
  BeltBound γ ν (rootPair f) D

theorem grazing_boltzmann (hd : 2 ≤ d) (hv : 0 ≤ ν) (hn : ν < 2)
    (hδ : δ ∈ Ioc 0 1) (γ : ℝ) (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) :
    GrazingBound γ ν f (8 * diss (product γ (grazingLaw d ν δ)) f) := by
  intro S hs
  exact (grazing_belts hd hv hn hδ γ (rootPair_meas hf) S hs).trans
    (mul_le_mul_of_nonneg_left (root_le _ hp) (zero_le _))

end P23081.V3

