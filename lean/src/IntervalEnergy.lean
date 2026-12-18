import TrajectoryLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a b x y H₀ : ℝ} {B : Kernel} {f : ℝ → Density d} {h P : ℝ → ℝ}

theorem InstantTail.interval (hs : InstantTail d H₀ B P) (h₀ : 0 < H₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ R : ℝ in atTop, let m := lowerTail (quotientCost P) R
      0 < m ∧ ∀ {a b x y : ℝ} {f : ℝ → Density d} {h : ℝ → ℝ},
        EntropyTrajectory B f h a b → h a ≤ H₀ → a ≤ x → y ≤ b → x ≤ y →
        (∫⁻ t in Ioc x y, tailEnergy R (f t)) ≤
          C * ENNReal.ofReal (1/m) * ENNReal.ofReal (h x-h y) +
            ice R * iceMass d * ENNReal.ofReal (y-x) := by
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with R hR
  obtain ⟨hm,hp⟩ := hR
  let m := lowerTail (quotientCost P) R
  refine ⟨hm,?_⟩
  intro a b x y f h hf hh hx hy he
  calc
    _ ≤ ∫⁻ t in Ioc x y, C * ENNReal.ofReal (1/m) * diss B (f t) + ice R * iceMass d := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hp _ (hf.level h₀ hh ⟨hx.trans ht.1.le,ht.2.trans hy⟩)
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top),
        setLIntegral_const,Real.volume_Ioc]
      exact add_le_add (mul_le_mul_of_nonneg_left (hf.loss hx hy he) (zero_le _)) le_rfl

end P23081.V3

