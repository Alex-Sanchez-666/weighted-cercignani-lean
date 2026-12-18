import PowerAngular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {b : ℝ → ℝ} {I : Set ℝ}

lemma polar_meas (d : ℕ) (hm : Measurable b) : Measurable (polarWeight d b) := by
  unfold polarWeight
  fun_prop

lemma second_on (hm : Measurable b) (hI : MeasurableSet I) (hs : I ⊆ front)
    (hi : IntegrableOn (polarWeight d b) I) :
    IntegrableOn (fun θ => polarWeight d b θ * θ^2) I := by
  apply (hi.norm.mul_const ((π/2)^2)).mono'
    ((polar_meas d hm).mul (measurable_id.pow_const 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hI] with θ hθ
  have ht := hs hθ
  simp only [id_eq, Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg θ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) (abs_nonneg _)

lemma angular_of_set (hd : 2 ≤ d) (hm : Measurable b) (hp : ∀ θ ∈ front, 0 ≤ b θ)
    (hi : IntegrableOn (fun θ => polarWeight d b θ * θ^2) front)
    (hv : 0 < volume I) (hs : I ⊆ front) (hn : ∀ θ ∈ I, polarWeight d b θ ≠ 0) :
    Angular d b := by
  refine ⟨hd,hm,hp,(polar_int_iff d hm hp _).mpr hi,?_⟩
  rw [polar_int_eq d hm hp,integral_pos_iff_support_of_nonneg_ae _ hi,
    Measure.restrict_apply' front_meas]
  · exact hv.trans_le (measure_mono (fun θ hθ =>
      ⟨mul_ne_zero (hn θ hθ) (pow_ne_zero _ (hs hθ).1.ne'),hs hθ⟩))
  · filter_upwards [ae_restrict_mem front_meas] with θ ht
    exact mul_nonneg (weight_pos hp d ht) (sq_nonneg _)

theorem angular_of_secondMass (hd : 2 ≤ d) (hm : Measurable b)
    (hp : ∀ θ ∈ front, 0 ≤ b θ) (hh : 0 < secondMass d b) : Angular d b := by
  unfold secondMass at hh
  rw [← polar_int_eq d hm hp (fun θ => θ^2)] at hh
  exact ⟨hd,hm,hp,by by_contra h; exact hh.ne' (integral_undef h),hh⟩


theorem angular_of_cutoff (hd : 2 ≤ d) (hm : Measurable b) (hp : ∀ θ ∈ front, 0 ≤ b θ)
    (hh : 0 < ∫ θ in front, polarWeight d b θ) : Angular d b ∧ IsFiniteMeasure (beta d b) := by
  have hi : IntegrableOn (polarWeight d b) front := by
    by_contra h
    exact hh.ne' (integral_undef h)
  have hl : 0 ≤ᶠ[ae (volume.restrict front)] polarWeight d b :=
    (ae_restrict_mem front_meas).mono fun _ ht => weight_pos hp d ht
  rw [integral_pos_iff_support_of_nonneg_ae hl hi,Measure.restrict_apply' front_meas] at hh
  have ht : Integrable (fun _ : ℝ => (1:ℝ)) (beta d b) := by
    rw [polar_int_iff d hm hp]
    simpa using hi
  exact ⟨angular_of_set hd hm hp (second_on hm front_meas (Subset.refl _) hi) hh
    inter_subset_right (fun _ h => h.1), (integrable_const_iff.mp ht).resolve_left one_ne_zero⟩

end P23081.V3

