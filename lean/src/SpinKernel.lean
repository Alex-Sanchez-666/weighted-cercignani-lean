import SpinChain
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

variable {A : VelocityMap}

theorem Mixes.inj (ha : Mixes A) : Function.Injective (LinearMap.id - A : VelocityMap) := by
  intro x y he
  have hh : (LinearMap.id - A : VelocityMap) (x-y) = 0 := by rw [map_sub,he,sub_self]
  exact sub_eq_zero.mp (ha _ (sub_eq_zero.mp hh).symm)

noncomputable def Mixes.partner (ha : Mixes A) : R3 ≃ₗ[ℝ] R3 :=
  LinearEquiv.ofBijective (LinearMap.id - A : VelocityMap)
    ⟨ha.inj,LinearMap.injective_iff_surjective.mp ha.inj⟩

theorem Mixes.det (ha : Mixes A) : LinearMap.det (LinearMap.id - A : VelocityMap) ≠ 0 := by
  have hu := (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr ha.inj)
  exact (hu.map LinearMap.det).ne_zero

noncomputable def spinJac (A : VelocityMap) := |(LinearMap.det (LinearMap.id - A : VelocityMap))⁻¹|

theorem Mixes.integral (ha : Mixes A) (F : R3 → ℝ) (hf : Measurable F) (x v : R3) :
    (∫ y, F (spinAt A x y + v)) = spinJac A * ∫ w, F w := by
  let B : VelocityMap := LinearMap.id - A
  let H := fun w => F (A x+v+w)
  have hm : Measurable H := hf.comp (by fun_prop)
  have he (y : R3) : F (spinAt A x y + v) = H (B y) := by
    unfold H B spinAt
    simp only [map_sub,LinearMap.sub_apply,LinearMap.id_apply]
    congr 1
    abel
  simp_rw [he]
  rw [← integral_map B.continuous_of_finiteDimensional.measurable.aemeasurable
    hm.aestronglyMeasurable,Measure.map_linearMap_addHaar_eq_smul_addHaar _ ha.det,
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
  exact congrArg (fun w => spinJac A*w) (integral_add_left_eq_self F (A x+v))

noncomputable def Mixes.kernel (ha : Mixes A) (ρ : R3 → ℝ) (x v w : R3) :=
  spinJac A * ρ (ha.partner.symm (w - (A x+v)))

theorem Mixes.smooth (ha : Mixes A) {ρ : R3 → ℝ} (hr : Measurable ρ)
    (hg : Measurable g) (x v : R3) :
    (∫ y, ρ y * g (spinAt A x y + v)) = ∫ w, ha.kernel ρ x v w * g w := by
  let F := fun w => ρ (ha.partner.symm (w - (A x+v))) * g w
  have hm : Measurable F := (hr.comp (ha.partner.symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp
    (measurable_id.sub_const _))).mul hg
  have he (y : R3) : spinAt A x y + v - (A x+v) = ha.partner y := by
    change y + A (x-y) + v - (A x+v) = y - A y
    rw [map_sub]; abel
  have hh := ha.integral F hm x v
  simp only [F,he,LinearEquiv.symm_apply_apply] at hh
  simp only [Mixes.kernel,mul_assoc,integral_const_mul]
  exact hh
end P23081
