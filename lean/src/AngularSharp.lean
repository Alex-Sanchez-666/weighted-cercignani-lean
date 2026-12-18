import ShellNecessity
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {m L γ : ℝ} {W b : ℝ → ℝ} {X Y : Set (Density d)} {B : Kernel}

lemma Controls.restrict (h : Controls Y B W) (hh : X ⊆ Y) : Controls X B W := by
  obtain ⟨c,hc,hf,he⟩ := h
  exact ⟨c,hc,hf,fun f hx => he f (hh hx)⟩

theorem Angular.angular_tail (h : Angular 3 b) (hg : -(3:ℝ) < γ) (hw : Radial W)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (ha : ContinuousOn F (Ioi 0))
    {S : Set (Density 3)} (h₀ : radialTests m L F ⊆ S) (h₁ : ∀ f ∈ S, Capped L f) :
    Controls S (product γ b) W ↔ Below W (A (beta 3 b) γ) :=
  ⟨fun hc => h.radial_necessary hg hw hm hm' hl ha (hc.restrict h₀),
    fun hc => (h.capped hl hw hc).restrict (fun {f} hf => h₁ f hf)⟩

theorem Angular.upper_only (h : Angular 3 b) (hg : -(3:ℝ) < γ) (hw : Radial W)
    (hl : 1 < L) (ha : ContinuousOn F (Ioi 0)) :
    Controls (boundedRatios 0 L F) (product γ b) W ↔ Below W (A (beta 3 b) γ) := by
  apply h.angular_tail hg hw (by norm_num : (0:ℝ)<1/2) (by norm_num) hl ha
  · intro f hf
    obtain ⟨p,hp,hc,hb,hu⟩ := tests_in_ratios hf
    exact ⟨p,hp,hc,hb.mono fun _ hx => le_trans (by norm_num) hx,hu⟩
  rintro f ⟨_,_,hc,_⟩; exact hc

end P23081.V3

