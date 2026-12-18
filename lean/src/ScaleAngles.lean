import RadialFactor
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {b m : ℝ → ℝ} {r : ℝ}

lemma scaleAngles_polar (d : ℕ) (b m : ℝ → ℝ) (r θ : ℝ) :
    polarWeight d (scaleAngles b m r) θ = m r * polarWeight d b θ := by
  rw [polarWeight,scaleAngles,polarWeight,mul_assoc]

lemma Angular.scale_angles (h : Angular d b) (hm : Measurable m)
    (hp : ∀ r, 0 < r → 0 < m r) : AngularFamily d (scaleAngles b m) := by
  refine ⟨(hm.comp measurable_fst).mul (h.meas.comp measurable_snd),?_⟩
  intro r hr
  have hi : Measurable (scaleAngles b m r) := measurable_const.mul h.meas
  have hn : ∀ θ ∈ front, 0 ≤ scaleAngles b m r θ :=
    fun _ ht => mul_nonneg (hp _ hr).le (h.nonneg _ ht)
  refine ⟨h.dim,hi,hn,(polar_int_iff d hi hn _).mpr ?_,?_⟩
  · simp_rw [scaleAngles_polar,mul_assoc]
    exact h.mass_int.const_mul _
  rw [polar_int_eq d hi hn]
  simp_rw [scaleAngles_polar,mul_assoc]
  rw [integral_const_mul,← polar_int_eq d h.meas h.nonneg]
  exact mul_pos (hp _ hr) h.nonzero

lemma Angular.scale_value (h : Angular d b) (hp : 0 < m r) (F : ℝ → ℝ) :
    (∫ θ, F θ ∂beta d (scaleAngles b m r)) = m r * ∫ θ, F θ ∂beta d b := by
  have hi : Measurable (scaleAngles b m r) := measurable_const.mul h.meas
  have hn : ∀ θ ∈ front, 0 ≤ scaleAngles b m r θ :=
    fun _ ht => mul_nonneg hp.le (h.nonneg _ ht)
  rw [polar_int_eq d hi hn,polar_int_eq d h.meas h.nonneg]
  simp_rw [scaleAngles_polar,mul_assoc]
  rw [integral_const_mul]

lemma Angular.scale_bounded (h : Angular d b) (hp : ∀ r, 0 < r → 0 < m r ∧ m r ≤ 1) :
    SecondBound d (scaleAngles b m) := by
  refine ⟨_,h.nonzero,fun r hr => ?_⟩
  rw [h.scale_value (hp _ hr).1]
  exact mul_le_of_le_one_left h.nonzero.le (hp _ hr).2
end P23081.V3

