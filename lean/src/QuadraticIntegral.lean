import LandauForm
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {w : E → ℝ}

lemma quadratic_integral (hw : Integrable w μ) (hn : ∀ x, 0 ≤ w x)
    (hp : 0 < ∫ x, w x ∂μ) (g : E → ℝ) :
    ENNReal.ofReal ((∫ x, w x * g x ∂μ)^2) ≤
    ENNReal.ofReal (∫ x, w x ∂μ) *
      ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal ((g x)^2) ∂μ := by
  by_cases h : Integrable (fun x => w x * g x) μ
  swap
  · rw [integral_undef h]; simp
  let a := ∫ x, w x ∂μ
  let b := ∫ x, w x * g x ∂μ
  let m := b / a
  have ha : 0 < a := hp
  let L := fun x => (2*b)*(w x * g x) - (m*b) * w x
  have he : (∫ x, L x ∂μ) = b^2 := by
    unfold L
    rw [integral_sub (h.const_mul _) (hw.const_mul _),integral_const_mul,integral_const_mul]
    change 2*b*b - (m*b)*a = b^2
    unfold m
    field_simp
    ring
  change ENNReal.ofReal (b^2) ≤ ENNReal.ofReal a * _
  rw [← he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hL : Integrable L μ := (h.const_mul _).sub (hw.const_mul _)
  have hh' := integral_mono hL hL.pos_part (fun _ => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal hh').trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hL.pos_part
    (Eventually.of_forall fun x => le_max_right _ _)]
  apply lintegral_mono; intro x
  dsimp only
  rw [← ENNReal.ofReal_mul (hn _),← ENNReal.ofReal_mul ha.le]
  apply ENNReal.ofReal_le_ofReal
  refine max_le ?_ (mul_nonneg ha.le (mul_nonneg (hn x) (sq_nonneg _)))
  have hm : m*a = b := div_mul_cancel₀ b ha.ne'
  have hh := mul_nonneg (mul_nonneg ha.le (hn x)) (sq_nonneg (g x-m))
  unfold L
  rw [← hm]
  nlinarith

lemma line_CS {θ : ℝ} (ht : 0 < θ) (g : ℝ → ℝ) :
    ENNReal.ofReal ((∫ x in Ioc 0 θ, g x)^2) ≤
      ENNReal.ofReal θ * ∫⁻ x in Ioc 0 θ, ENNReal.ofReal ((g x)^2) := by
  have h : (∫ _ : ℝ in Ioc 0 θ, (1:ℝ)) = θ := by
    simp [Real.volume_real_Ioc,ht.le]
  have hw : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioc 0 θ)) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  simpa only [h,ENNReal.ofReal_one,one_mul] using
    quadratic_integral hw (fun _ => zero_le_one) (by rw [h]; exact ht) g

end P23081.V3

