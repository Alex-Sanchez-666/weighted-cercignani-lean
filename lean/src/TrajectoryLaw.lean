import TimeLoss
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open TimeMesh

structure EntropyTrajectory (B : Kernel) (f : ℝ → Density d) (h : ℝ → ℝ)
    (a b : ℝ) : Prop where
  order : a ≤ b
  states : ∀ t ∈ Icc a b, ∃ H₀, Gas H₀ (f t)
  positive : ∀ t ∈ Icc a b, 0 ≤ h t
  entropy_eq : ∀ t ∈ Icc a b, entropy (power 0) (f t) = ENNReal.ofReal (h t)
  continuous : AbsolutelyContinuousOnInterval h a b
  rate : Falling h a b
  dissipation : ∀ᵐ t ∂volume.restrict (Ioc a b), diss B (f t) ≤ ENNReal.ofReal (-deriv h t)

variable {a b x y H₀ : ℝ} {B : Kernel} {f : ℝ → Density d} {h : ℝ → ℝ}

lemma EntropyTrajectory.decreasing (hf : EntropyTrajectory B f h a b) :
    AntitoneOn h (Icc a b) :=
  fun _ hx _ hy he => decreases he (hf.rate.restrict hx.1 hy.2)
    (ac_restrict hf.continuous hx.1 hy.2 he)

lemma EntropyTrajectory.level (hf : EntropyTrajectory B f h a b)
    (hp : 0 < H₀) (hi : h a ≤ H₀) (hx : x ∈ Icc a b) :
    Gas H₀ (f x) := by
  obtain ⟨H',hh⟩ := hf.states _ hx
  refine {hh with cap := hp, capH := ?_}
  exact (hf.entropy_eq _ hx).le.trans
    (ENNReal.ofReal_le_ofReal ((hf.decreasing ⟨le_rfl,hf.order⟩ hx hx.1).trans hi))

theorem EntropyTrajectory.loss (hf : EntropyTrajectory B f h a b)
    (hx : a ≤ x) (hy : y ≤ b) (he : x ≤ y) :
    (∫⁻ t in Ioc x y, diss B (f t)) ≤ ENNReal.ofReal (h x-h y) :=
  total_drop he (hf.rate.restrict hx hy) (ac_restrict hf.continuous hx hy he)
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hx hy) hf.dissipation)

end P23081.V3

