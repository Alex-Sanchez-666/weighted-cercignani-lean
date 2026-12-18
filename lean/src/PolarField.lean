import TruncatedPower
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def polarWeight (d : ℕ) (b : ℝ → ℝ) (θ : ℝ) := b θ * sin θ^(d-2)

variable {b F : ℝ → ℝ} {s : ℝ}

lemma weight_pos (hb : ∀ θ ∈ front, 0 ≤ b θ) (d : ℕ) {θ : ℝ} (hθ : θ ∈ front) :
    0 ≤ polarWeight d b θ :=
  mul_nonneg (hb _ hθ) (pow_nonneg (Real.sin_pos_of_mem_Ioo (front_sub hθ)).le _)

lemma polar_int_iff (d : ℕ) (hm : Measurable b) (hp : ∀ θ ∈ front, 0 ≤ b θ)
    (g : ℝ → ℝ) : Integrable g (beta d b) ↔
    IntegrableOn (fun θ => polarWeight d b θ * g θ) front := by
  rw [beta,integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem front_meas] with θ ht
  exact congrArg (fun z => z * g θ) (ENNReal.toReal_ofReal (weight_pos hp d ht))

lemma polar_int_eq (d : ℕ) (hm : Measurable b) (hp : ∀ θ ∈ front, 0 ≤ b θ)
    (g : ℝ → ℝ) : (∫ θ, g θ ∂beta d b) =
    ∫ θ in front, polarWeight d b θ * g θ := by
  rw [beta,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem front_meas] with θ ht
  exact congrArg (fun z => z * g θ) (ENNReal.toReal_ofReal (weight_pos hp d ht))

lemma KickShape.integrable (hf : KickShape F) (h : Angular d b) (s : ℝ) :
    Integrable (fun θ => F (s*θ)) (beta d b) := by
  have hm := hf.meas
  apply (h.second.const_mul (s^2)).mono' (hm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  filter_upwards with θ
  rw [comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (hf.nonneg _),← mul_pow]
  exact hf.upper _

def polarField (d : ℕ) (b F : ℝ → ℝ) (s θ : ℝ) := polarWeight d b θ * F (s*θ)

lemma KickShape.polar (hf : KickShape F) (h : Angular d b) (s : ℝ) :
    IntegrableOn (polarField d b F s) front :=
  (polar_int_iff d h.meas h.nonneg _).mp (hf.integrable h s)

lemma KickShape.polar_nonneg (hf : KickShape F) (h : Angular d b) (s : ℝ) :
    0 ≤ᶠ[ae (volume.restrict front)] polarField d b F s :=
  (ae_restrict_mem front_meas).mono (fun _ ht =>
    mul_nonneg (weight_pos h.nonneg d ht) (hf.nonneg _))

lemma angular_field (h : Angular d b) (F : ℝ → ℝ) (s : ℝ) :
    angularValue (beta d b) F s = ∫ θ in front, polarField d b F s θ :=
  polar_int_eq d h.meas h.nonneg _

end P23081.V3

