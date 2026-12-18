import WeakBelts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped ContDiff
variable {F : Phase d → ℝ} {H G : LandField d}

lemma LandRep.agrees (h : LandRep F H) (g : LandRep F G) (i j : Fin d) :
    H i j =ᵐ[volume] G i j := by
  have hz : ∀ᵐ p, p ∈ away d → (H i j - G i j) p = 0 := by
    apply (away_open d).ae_eq_zero_of_integral_contDiff_smul_eq_zero ((h.loc i j).sub (g.loc i j))
    intro φ hφ hc hs
    have he : (∫ p, H i j p * φ p) = ∫ p, G i j p * φ p :=
      neg_injective ((h.weak i j φ hφ hc hs).symm.trans (g.weak i j φ hφ hc hs))
    have hi (u : Phase d → ℝ) (hu : LocallyIntegrableOn u (away d)) :
        Integrable (fun p => u p * φ p) := by
      have hk := hu.integrableOn_compact_subset hs hc.isCompact
      apply (hk.mul_continuousOn hφ.continuous.continuousOn hc.isCompact).integrable_of_forall_notMem_eq_zero
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport hp,mul_zero]
    simp only [smul_eq_mul,Pi.sub_apply,mul_comm (φ _),sub_mul]
    rw [integral_sub (hi _ (h.loc i j)) (hi _ (g.loc i j)),he,sub_self]
  filter_upwards [hz] with p hp
  rcases (norm_nonneg (p.1-p.2)).eq_or_lt with h0|h0
  · exact (h.diag i j p h0.symm).trans (g.diag i j p h0.symm).symm
  · exact sub_eq_zero.mp (hp h0)

lemma LandRep.cost_eq (h : LandRep F H) (g : LandRep F G) (γ : ℝ) :
    landCost γ H = landCost γ G := by
  apply lintegral_congr_ae
  have he : ∀ᵐ p, ∀ i j, H i j p = G i j p :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h.agrees g i j
  filter_upwards [he] with p hp
  simp only [fieldCost,hp]

lemma LandRep.value {f : Density d} (h : LandRep (rootPair f) H) (γ : ℝ) :
    landau γ f = landCost γ H / 2 := by
  unfold landau
  refine le_antisymm (iInf_le_of_le H (iInf_le _ h)) ?_
  refine le_iInf fun G => le_iInf fun g => ?_
  rw [h.cost_eq g γ]

end P23081.V3

