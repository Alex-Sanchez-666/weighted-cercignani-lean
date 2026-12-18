import SpinApprox
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

variable {ρ : R3 → ℝ}

structure PartnerWeight (ρ : R3 → ℝ) : Prop where
  cont : Continuous ρ
  compact : HasCompactSupport ρ
  nonneg : ∀ y, 0 ≤ ρ y
  unit : (∫ y, ρ y) = 1

theorem PartnerWeight.jensen (h : PartnerWeight ρ) {F : R3 → ℝ} (hf : Continuous F) :
    (∫ y, ρ y * F y)^2 ≤ ∫ y, ρ y * F y ^ 2 := by
  let a := ∫ y, ρ y*F y
  have hi := weightedPartner h.cont h.compact (hf.pow 2)
  have hj := (weightedPartner h.cont h.compact hf).const_mul (2*a)
  have hk := (h.cont.integrable_of_hasCompactSupport (μ := volume) h.compact).mul_const (a^2)
  have hh := integral_nonneg (μ := volume)
    (fun y => mul_nonneg (h.nonneg y) (sq_nonneg (F y-a)))
  simp_rw [show ∀ y, ρ y*(F y-a)^2 = (ρ y*F y^2-2*a*(ρ y*F y))+ρ y*a^2 from fun y => by ring] at hh
  rw [integral_add (hi.sub' hj) hk,integral_sub hi hj,integral_const_mul,integral_mul_const,h.unit] at hh
  unfold a at hh
  linarith

theorem PartnerWeight.square (h : PartnerWeight ρ) (hg : Continuous g) (x : R3)
    {D : ℝ} (hd : ∀ y, ρ y ≤ D) :
    (spinApprox ρ g x-g x)^2 ≤ D * ∫ y in tsupport ρ, spinResidual g (x,y) ^ 2 := by
  have hc : Continuous (fun y => spinResidual g (x,y)) :=
    (residualContinuous hg).comp (continuous_const.prodMk continuous_id)
  rw [spinApproxError h.cont h.compact h.unit hg]
  refine (h.jensen hc).trans ?_
  have hi := (hc.pow 2).continuousOn.integrableOn_compact (μ := volume) h.compact
  rw [← integral_const_mul,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport ρ) (f := fun y => ρ y*spinResidual g (x,y)^2) (by
      intro y hy; simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul])]
  exact integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (h.nonneg y) (sq_nonneg _))
    (hi.const_mul D) (Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (hd y) (sq_nonneg _))
end P23081
