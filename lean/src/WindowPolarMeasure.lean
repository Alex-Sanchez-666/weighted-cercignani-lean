import ShrinkingLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν p r θ : ℝ} {χ : ℝ → ℝ}
def capMeasure (ν θ : ℝ) := θ^2 + θ^(1-ν)

lemma cap_int {ν : ℝ} (h : ν < 2) : IntegrableOn (capMeasure ν) front := by
  have hh : IntegrableOn (fun x : ℝ => x^2) front :=
    (show Continuous (fun x : ℝ => x^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hh.add (low_int h (by positivity))

lemma Window.polar_positive (h : Window d ν p χ) (hr : 0 < r) (ht : θ ∈ front) :
    0 < polarWeight d (windowB d ν p χ r) θ :=
  mul_pos (zero_lt_one.trans_le (h.base hr ht))
    (pow_pos (Real.sin_pos_of_mem_Ioo (front_sub ht)) _)

lemma Window.cap (h : Window d ν p χ) (hr : 0 < r) (ht : θ ∈ front) :
    polarWeight d (windowB d ν p χ r) θ * θ^2 ≤ capMeasure ν θ := by
  apply le_trans (mul_le_mul_of_nonneg_right (h.majorant hr ht) (sq_nonneg _))
  have hi := second_low ht.1 ν 1
  rw [one_mul,one_pow,one_mul] at hi
  rw [add_mul,one_mul,hi,capMeasure]

lemma Window.angular (h : Window d ν p χ) (hr : 0 < r) : Angular d (windowB d ν p χ r) := by
  have hm : Measurable (windowB d ν p χ r) :=
    (window_meas _ _ _ h.meas).comp (measurable_const.prodMk measurable_id)
  have ha : ∀ θ ∈ front, 0 ≤ windowB d ν p χ r θ := fun _ ht => zero_le_one.trans (h.base hr ht)
  have hi : IntegrableOn (fun θ => polarWeight d (windowB d ν p χ r) θ * θ^2) front := by
    apply (cap_int h.finite).mono'
    · exact ((hm.mul (measurable_id.sin.pow_const _)).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem front_meas] with θ ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h.polar_positive hr ht).le (sq_nonneg _))]
    exact h.cap hr ht
  refine ⟨h.dim,hm,ha,(polar_int_iff d hm ha _).mpr hi,?_⟩
  rw [polar_int_eq d hm ha]
  have hs : ∀ᵐ x ∂volume.restrict front, 0 ≤ polarWeight d (windowB d ν p χ r) x * x^2 :=
    (ae_restrict_mem front_meas).mono fun _ ht =>
      mul_nonneg (h.polar_positive hr ht).le (sq_nonneg _)
  rw [integral_pos_iff_support_of_nonneg_ae hs hi]
  have hh : 0 < volume.restrict front front := by
    rw [Measure.restrict_apply front_meas,inter_self,front,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith [pi_pos])
  apply hh.trans_le
  exact measure_mono (fun x hx => (mul_pos (h.polar_positive hr hx) (sq_pos_of_pos hx.1)).ne')

lemma Window.second (h : Window d ν p χ) : SecondBound d (windowB d ν p χ) := by
  have hh (r : ℝ) (hr : 0 < r) :
      (∫ θ, θ^2 ∂beta d (windowB d ν p χ r)) ≤ ∫ θ in front, capMeasure ν θ := by
    have hi := h.angular hr
    rw [polar_int_eq d hi.meas hi.nonneg]
    exact setIntegral_mono_on hi.mass_int (cap_int h.finite) front_meas (fun _ ht => h.cap hr ht)
  exact ⟨_,(h.angular zero_lt_one).nonzero.trans_le (hh _ zero_lt_one),hh⟩

end P23081.V3

