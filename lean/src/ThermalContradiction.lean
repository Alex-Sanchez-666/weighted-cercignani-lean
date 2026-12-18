import ThermalError
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : ℕ → Vel d → ℝ} {t : ℕ → ℝ} {H₀ : ℝ} {u : Vel d → ℝ}

lemma perturb_free [NeZero d] (h : ∀ n, Gas H₀ (f n)) (ht : ∀ n, 0 < t n)
    (hu : SqInt u) (hs : Strong2 (fun n => normalized (f n) (t n)) u)
    (he : Tendsto (fun n => ENNReal.ofReal (t n)⁻¹ * errorMass (f n)) atTop (𝓝 0)) :
    MomentFree (perturb u) := by
  refine ⟨bell_cont.measurable.mul hu.meas,perturb_finite hu,?_⟩
  intro a b c
  have h₀ : Strong2 (fun _ => fun x => quad a b c x * bell x)
      (fun x => quad a b c x * bell x) := by simp [Strong2,mass2]
  have hp := hs.pair h₀ (fun n => (h n).normalized_sq _) (fun _ => thermal_test a b c)
    hu (thermal_test a b c)
  simp_rw [← thermal_pair] at hp
  have hq := ENNReal.tendsto_ofReal (hp.const_mul 2).abs
  have hh := ENNReal.Tendsto.const_mul he (Or.inr
    (ENNReal.ofReal_ne_top (r:=|a|+‖b‖+|c|)))
  rw [mul_zero] at hh
  have hz := le_of_tendsto_of_tendsto' hq hh (fun n => by
    rw [← Real.enorm_eq_ofReal_abs]
    exact (h n).error_est (ht n) a b c)
  rw [nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero,abs_nonpos_iff] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem perturb_contradiction (h : ∀ n, Gas H₀ (f n)) (ht : ∀ n, 0 < t n)
    (hn : ∀ n, baseH (f n) = ENNReal.ofReal (t n^2))
    (hs : SpinClose (fun n => variation (normalized (f n) (t n)) anchorM))
    (hk : Tight2 (fun n => normalized (f n) (t n)))
    (he : Tendsto (fun n => ENNReal.ofReal (t n)⁻¹ * errorMass (f n)) atTop (𝓝 0)) : False := by
  have hd := (h 0).dim
  letI : NeZero d := ⟨by omega⟩
  have hi (n) := (h n).normalized_sq (t n)
  have hm (n) := (h n).normalized_mass (ht n) (hn n)
  obtain ⟨φ,hφ,v,hv,hc,hj⟩ := compact_variation hd hi (fun n => (hm n).le) hk
    anchorM_sq anchorM_cont anchorM_mass hs
  have hf := perturb_free (f:=f ∘ φ) (t:=t ∘ φ) (fun n => h _) (fun n => ht _) hv hc
    (he.comp hφ.tendsto_atTop)
  have hz := perturb_zero hd hj hf
  have h1 : mass2 v = 1 := by
    apply tendsto_nhds_unique (hc.mass (fun n => hi _) hv)
    simp only [comp_apply,hm]
    exact tendsto_const_nhds
  have h0 : mass2 v = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (v x)) hv.int).mpr
    filter_upwards [hz] with x hx
    simp [hx]
  linarith

end P23081.V3

