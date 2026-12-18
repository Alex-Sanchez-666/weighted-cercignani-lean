import GrazingLaw
import StripIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t : ℝ}

lemma grazing_base (hn : ν < 2) (hd : δ ∈ Ioc 0 1) :
    ∀ x ∈ Ioo 0 δ, 0 ≤ (2-ν)*δ^(ν-2)*x^(-1-ν) := by
  intro x hx
  have hx1 := hx.1
  have hd1 := hd.1
  have := sub_pos.mpr hn
  positivity

lemma grazing_mass (d : ℕ) (hn : ν < 2) (hd : δ ∈ Ioc 0 1) :
    Integrable (fun θ : ℝ => θ^2) (beta d (grazingLaw d ν δ)) ∧
      (∫ θ : ℝ, θ^2 ∂beta d (grazingLaw d ν δ)) = 1 := by
  let g := fun x => (2-ν)*δ^(ν-2)*x^(-1-ν)
  have hm : Measurable g := measurable_const.mul (measurable_id.pow_const _)
  have hp := hd.1
  have he : (fun θ => g θ * θ^2) =ᵐ[volume.restrict (Ioo 0 δ)]
      fun θ => ((2-ν)*δ^(ν-2))*θ^(1-ν) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp only [g]
    rw [mul_assoc,← Real.rpow_two x,← Real.rpow_add hx.1,show -1-ν+2=1-ν by ring]
  constructor
  · apply strip_integrable d (grazing_front hd) measurableSet_Ioo hm (grazing_base hn hd)
    exact ((low_int hn hp.le).mono_set Ioo_subset_Ioc_self).const_mul _ |>.congr he.symm
  rw [grazingLaw,strip_integral d (grazing_front hd) measurableSet_Ioo hm (grazing_base hn hd),
    integral_congr_ae he,integral_const_mul,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hp.le,integral_rpow (Or.inl (by linarith)),
    show 1-ν+1=2-ν by ring,Real.zero_rpow (by linarith),sub_zero,
    show ν-2=-(2-ν) by ring,Real.rpow_neg hp.le]
  have hv := sub_pos.mpr hn
  field_simp

lemma grazing_angular (hdim : 2 ≤ d) (hn : ν < 2) (hd : δ ∈ Ioc 0 1) :
    Angular d (grazingLaw d ν δ) :=
  ⟨hdim,grazing_meas _ _ _,strip_nonneg d (grazing_base hn hd),
    (grazing_mass d hn hd).1,by rw [(grazing_mass d hn hd).2]; norm_num⟩

end P23081.V3

