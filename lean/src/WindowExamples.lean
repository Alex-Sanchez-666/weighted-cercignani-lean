import ShellExamples
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {p H₀ D₀ : ℝ} {χ : ℝ → ℝ}

lemma Window.two_example (h : Window d 1 p χ) (h₀ : 0 < H₀) (hd : 0 < D₀) :
    Controls {f : Density d | Gas H₀ f} (coupled 2 (windowB d 1 p χ)) (fun _ => 1) ∧
    Comparable (energyCeiling d (coupled 2 (windowB d 1 p χ)) H₀ D₀)
      (fun r => (wpModel 2 1 p r)⁻¹) := by
  refine ⟨(h.strong (two_kinetic d) h₀).mpr (min_le_left _ _),?_⟩
  have hm : ∀ᶠ s in atTop, 1 ≤ wpModel 2 1 p s := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    have hh := Real.one_le_rpow hs (sub_nonneg.mpr (show wpCritical 1 p ≤ 2 from min_le_left _ _))
    rw [wpModel]; split
    · exact hh
    exact one_le_mul_of_one_le_of_one_le hh (le_add_of_nonneg_right (Real.log_nonneg hs))
  have hn := hm.mono fun _ hx => zero_le_one.trans hx
  have hl := wp_weight_pos 2 1 p
  have hb := wp_weight 2 1 p
  have hle {P Q : ℝ → ℝ} (hu : Below P Q) : Below P (fun s => 1+Q s) := by
    obtain ⟨c,hc,hh⟩ := hu
    exact ⟨c,hc,hh.mono fun s hs => hs.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le)⟩
  exact (h.wp_energy (two_kinetic d) h₀ hd).chain
    ((show Comparable (remaining (windowWeight 2 1 p)) (remaining (wpModel 2 1 p)) from
       ⟨reciprocal_scale hn hl (hle hb.2),reciprocal_scale hl hn (hle hb.1)⟩).chain
      (reciprocal_cost hm))

theorem Window.p_one (h : Window d 1 1 χ) (h₀ : 0 < H₀) (hd : 0 < D₀) :
    Comparable (energyCeiling d (coupled 2 (windowB d 1 1 χ)) H₀ D₀) (fun r => r⁻¹) := by
  have he : wpModel 2 1 1 = id := by
    funext r; norm_num [wpModel,wpCritical,power]
  simpa only [he,id_eq] using (h.two_example h₀ hd).2

theorem Window.p_two (h : Window d 1 2 χ) (h₀ : 0 < H₀) (hd : 0 < D₀) :
    Comparable (energyCeiling d (coupled 2 (windowB d 1 2 χ)) H₀ D₀) (fun r => (log r)⁻¹) := by
  have he : wpModel 2 1 2 = logRate := by
    funext r; norm_num [wpModel,wpCritical,ramp]
  have ht := (h.two_example h₀ hd).2
  rw [he] at ht
  have hv : ∀ᶠ r in atTop, 1 ≤ log r := by
    simpa using (log_model (q:=1) zero_le_one).2
  rw [show (fun r => (logRate r)⁻¹) = remaining log by ext r; simp [logRate,remaining]] at ht
  exact ht.chain (reciprocal_cost hv)

end P23081.V3

