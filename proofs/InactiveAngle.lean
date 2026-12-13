import ExplicitEstimate
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

structure FiniteAngular (b : ℝ → ℝ) : Prop where
  meas : Measurable b
  pos : ∀ t ∈ Ioc (0:ℝ) π, 0 ≤ b t
  angular : IntegrableOn (fun t => t^2 * folded b t) (Ioc 0 (π/2))

variable {b : ℝ → ℝ}

theorem FiniteAngular.zeroSurface (hb : FiniteAngular b) (hz : ¬0 < angularMoment b)
    {u : R3} (hu : u ≠ 0) : ∀ᵐ y ∂surface, b (deflection u y) = 0 := by
  have pos (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (π/2)) :
      0 ≤ b t ∧ 0 ≤ b (π-t) ∧ 0 < sin t := by
    have := Real.pi_pos
    exact ⟨hb.pos _ ⟨ht.1,by linarith [ht.2]⟩,hb.pos _ ⟨by linarith [ht.2],by linarith [ht.1]⟩,
      sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])⟩
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (π/2))] (fun t => t^2 * folded b t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨h₁,h₂,h₃⟩ := pos t ht
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg h₁ h₂) h₃.le)
  have he := integral_nonneg_of_ae hn
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hb.angular).mp (le_antisymm
    (le_of_not_gt fun h => hz (mul_pos (by positivity : 0 < 2*π) h)) he)
  have hm : Measurable (deflection u) := measurable_arccos.comp (by fun_prop)
  have hi : (∫⁻ y, ENNReal.ofReal |b (deflection u y)| ∂surface) = 0 := by
    rw [angularUnfold hu (F := fun t _ => ENNReal.ofReal |b t|)
      (hb.meas.abs.ennreal_ofReal.comp measurable_fst)]
    refine Eq.trans (lintegral_congr_ae ?_) (lintegral_zero (μ := angles))
    have hh : ∀ᵐ a ∂angles, a.1^2 * folded b a.1 = 0 := Measure.quasiMeasurePreserving_fst.ae ha
    filter_upwards [angleRange,hh] with a ht hx
    obtain ⟨h₁,h₂,h₃⟩ := pos a.1 ht
    change a.1^2 * ((b a.1 + b (π-a.1))*sin a.1) = 0 at hx
    have h := (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left
      (pow_ne_zero _ ht.1.ne'))).resolve_right h₃.ne'
    simp [show b a.1 = 0 by linarith,show b (π-a.1) = 0 by linarith]
  filter_upwards [(lintegral_eq_zero_iff (hb.meas.comp hm).abs.ennreal_ofReal).mp hi] with y hy
  exact abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hy)
end P23081
