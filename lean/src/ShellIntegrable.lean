import ReviewVariation
import GasEquiv
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped ContDiff

variable {a b : ℝ} {g w : ℝ → ℝ}

lemma closed_multiplier {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hf : ContinuousOn F (Icc a b)) (hg : Continuous g)
    (hs : tsupport g ⊆ Icc a b) :
    Integrable (fun r => g r • F r) μR := by
  have hh : support (fun r => g r • F r) ⊆ Icc a b := by
    intro x hx
    apply hs
    apply subset_tsupport g
    intro he
    exact hx (by simp only [he,zero_smul])
  exact (integrableOn_iff_integrable_of_support_subset hh).mp
    ((hg.continuousOn.smul hf).integrableOn_compact isCompact_Icc)

theorem annular_criterion (ha : 0 < a) (hab : a < b)
    (hw : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ w r) (hp : ∀ r ∈ Ioo a b, 0 < w r) :
    (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Icc a b →
      (∀ i ∈ ({0,1,2} : Set (Fin 6)),
        (∫ x : R3, (M x*g ‖x‖) • tests w ‖x‖) i = 0) →
      HasDerivAt (weighted3 w g) 0 0) ↔ RationalOn w a b := by
  rw [← paperVariation ha hab hw hp]
  constructor
  · exact fun h g hg hs _ => h g hg hs
  intro h g hg hs
  refine h g hg hs (closed_multiplier ?_ hg.continuous hs)
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have he := (hw r hr).continuousAt
  rw [continuousAt_pi]
  intro i
  fin_cases i <;> simp [tests,vec] <;> fun_prop

end P23081.V3

