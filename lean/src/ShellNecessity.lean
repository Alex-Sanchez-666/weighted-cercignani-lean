import RadialWitness
import TiltCompare
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : ℝ → V} {m L γ : ℝ} {W b : ℝ → ℝ}

theorem Angular.radial_necessary (h : Angular 3 b) (hg : -(3:ℝ) < γ) (hw : Radial W)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (ha : ContinuousOn F (Ioi 0))
    (hu : Controls (radialTests m L F) (product γ b) W) : Below W (A (beta 3 b) γ) := by
  obtain ⟨c,hc,hcf,hh⟩ := hu
  have hc' := ENNReal.toReal_pos hc.ne' hcf
  obtain ⟨K,hK,hk⟩ := shell_moves
  obtain ⟨C,hC,hp⟩ := h.perturb_upper (γ:=γ) (by simpa using hg)
  obtain ⟨D,hd,hd'⟩ := hw.comp
  let P := rawA 3 (fun _ => b) γ
  have hP := (h.profiles γ).1
  obtain ⟨E,hE,hE'⟩ := hP.comp
  let n := rungNumber V
  let G := (n:ℝ)*K*(8*exp 1)
  have gn : 0 < G := by unfold G n rungNumber; positivity
  have hd₀ := zero_lt_one.trans_le hd
  have he₀ := zero_lt_one.trans_le hE
  apply Below.trans _ hP.shift_cmp.1
  refine ⟨(9*D)*(C.toReal+1)*E*G/c.toReal,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (n:ℝ)] with R hr hn
  let s := rungs R n
  obtain ⟨a,t,ha',ht,hb,hf⟩ := radial_witness ha hm hm' hl hr
  have h₁ : ∀ i, 1 ≤ s i := rungs_one hr
  have h₂ : Separated s := rungs_sep hr n
  have he := layout_positive h₂ h₁ ha'
  obtain ⟨h₃,h₄⟩ := rungs_located hr hn a K
  have hi : Integrable (fun x => maxwell x * (mix s a x)^2) := by
    simpa only [standard3,Real.rpow_zero,mul_one] using
      energyIntCompact (mixSmooth s a).continuous (mixCompact s a) 0
  have h₅ := h₃.entropy hr hw hd hd' hi hb
  rw [← energy_zero] at h₅
  have h₆ := h₄.bill hr hP hE' (layout_pos hK s a) (layout_int _ _ _)
  exact compare_tilt hc hcf hC (hw.pos R hr) (hP.pos R hr) hd gn hE he ht (hh _ hf) h₅
    ((hp (mixSmooth s a).continuous.measurable (layout_meas K s a) (layout_pos hK s a)
      (layout_moves hk s a) hb).trans
      (mul_le_mul_of_nonneg_left (h₆.trans (mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (layout_mass h₂ h₁ a hK)) (zero_le _))) (zero_le _)))

end P23081.V3

