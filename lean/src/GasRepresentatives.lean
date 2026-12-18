import RepresentativeCosts
import GasEquiv
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ : ℝ} {f g : Density d}

/-- Nonnegative Lebesgue representatives are allowed to fail the bound
    on a null set. All integrals use their almost-everywhere values. -/
def LebesgueGas (H₀ : ℝ) (f : Density d) : Prop :=
  2 ≤ d ∧ 0 < H₀ ∧ AEMeasurable f volume ∧ (∀ᵐ x, 0 ≤ f x) ∧
  (∫ x, f x) = 1 ∧ (∫ x, f x • x) = (0 : Vel d) ∧
  (∫ x, ‖x‖^2 * f x) = (d:ℝ) ∧ Integrable (signedInfo f) ∧ (∫ x, signedInfo f x) ≤ H₀

lemma representative_moments (h : f =ᵐ[volume] g) :
    (∫ x, f x • x) = (∫ x, g x • x) ∧
    (∫ x, ‖x‖^2 * f x) = (∫ x, ‖x‖^2 * g x) ∧
    signedInfo f =ᵐ[volume] signedInfo g := by
  refine ⟨integral_congr_ae ?_,integral_congr_ae ?_,?_⟩
  all_goals filter_upwards [h] with x hx
  · rw [hx]
  · rw [hx]
  · simp only [signedInfo,hx]

theorem lebesgue_gas : LebesgueGas H₀ f ↔ ∃ g, f =ᵐ[volume] g ∧ Gas H₀ g := by
  constructor
  · rintro ⟨hd,hp,hm,hn,h0,h1,h2,hi,hs⟩
    let g := fun x => max (hm.mk f x) 0
    have he : f =ᵐ[volume] g := by
      filter_upwards [hm.ae_eq_mk,hn] with x hx hh
      exact (max_eq_left hh).symm.trans (congrArg (fun z => max z 0) hx)
    obtain ⟨he1,he2,he3⟩ := representative_moments he
    refine ⟨g,he,gas_iff_original.mpr ⟨hd,hp,hm.measurable_mk.max measurable_const,
      fun _ => le_max_right _ _,(integral_congr_ae he).symm.trans h0,he1.symm.trans h1,
      he2.symm.trans h2,hi.congr he3,?_⟩⟩
    exact (integral_congr_ae he3).symm.trans_le hs
  rintro ⟨g,he,hg⟩
  obtain ⟨he1,he2,he3⟩ := representative_moments he
  obtain ⟨hd,hp,hm,hn,h0,h1,h2,hi,hs⟩ := gas_iff_original.mp hg
  exact ⟨hd,hp,hm.aemeasurable.congr he.symm,he.mono fun x hx => hx.symm ▸ hn x,
    (integral_congr_ae he).trans h0,he1.trans h1,he2.trans h2,hi.congr he3.symm,
    (integral_congr_ae he3).trans_le hs⟩

theorem controls_representatives [NeZero d] {S : Set (Density d)} {B : Kernel} {W : ℝ → ℝ} :
    Controls {f | ∃ g ∈ S, f =ᵐ[volume] g} B W ↔ Controls S B W := by
  constructor
  · rintro ⟨c,hc,hf,hu⟩
    exact ⟨c,hc,hf,fun f h => hu f ⟨f,h,EventuallyEq.rfl⟩⟩
  rintro ⟨c,hc,hf,hu⟩
  refine ⟨c,hc,hf,?_⟩
  rintro f ⟨g,hg,he⟩
  rw [diss_congr_ae he,entropy_congr_ae he]
  exact hu g hg

end P23081.V3

