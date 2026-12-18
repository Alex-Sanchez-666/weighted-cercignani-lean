import TimeFactor
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open TimeMesh
variable {B : Kernel} {H₀ a b : ℝ} {f : ℝ → Density d} {h : ℝ → ℝ}

theorem Controls.relaxation (hc : Controls {f : Density d | Gas H₀ f} B (power 0))
    (h₀ : 0 < H₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b x y : ℝ} {f : ℝ → Density d} {h : ℝ → ℝ},
      EntropyTrajectory B f h a b → h a ≤ H₀ → a ≤ x → y ≤ b → x ≤ y →
      h y ≤ h x * exp (-c*(y-x)) := by
  obtain ⟨c,hc,hc',hh⟩ := hc
  have hp := ENNReal.toReal_pos hc.ne' hc'
  refine ⟨c.toReal,hp,?_⟩
  intro a b x y f h hf hi hx hy he
  apply ac_decay he (ac_restrict hf.continuous hx hy he)
  have hd := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hx hy) hf.dissipation
  filter_upwards [hf.rate.restrict hx hy,hd,ae_restrict_mem measurableSet_Ioc] with t ht hu hg
  have hb : t ∈ Icc a b := ⟨hx.trans hg.1.le,hg.2.trans hy⟩
  have hl := (hh _ (hf.level h₀ hi hb)).trans hu
  rw [hf.entropy_eq _ hb,← ENNReal.ofReal_toReal hc',
    ← ENNReal.ofReal_mul hp.le,ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr ht.2)] at hl
  exact ⟨ht.1,by linarith only [hl]⟩

theorem Angular.relaxation {p : ℝ → ℝ} {γ : ℝ} (ha : Angular d p)
    (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) (hs : positiveRatio (K (beta d p) γ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {b t : ℝ} {f : ℝ → Density d} {h : ℝ → ℝ},
      EntropyTrajectory (product γ p) f h 0 b → h 0 ≤ H₀ → t ∈ Icc 0 b →
      h t ≤ h 0 * exp (-c*t) := by
  have hu := (ha.strong hg h₀).mpr hs
  rw [show (fun _ : ℝ => (1:ℝ)) = power 0 by ext x; simp [power]] at hu
  obtain ⟨c,hc,h⟩ := hu.relaxation h₀
  exact ⟨c,hc,fun hf hi ht => by simpa using h hf hi le_rfl ht.2 ht.1⟩

end P23081.V3

