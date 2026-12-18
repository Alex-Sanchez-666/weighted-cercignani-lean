import ThermalVariation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def normalized (f : Vel d → ℝ) (t : ℝ) (x : Vel d) := t⁻¹ * localRoot f x
def normalizedPair (f : Vel d → ℝ) (t : ℝ) (p : Phase d) :=
  t⁻¹ * (tensor2 bell bell p * fluctPair f p)

variable {f : Vel d → ℝ} {t H₀ : ℝ}

lemma Gas.normalized_sq (h : Gas H₀ f) (t : ℝ) : SqInt (normalized f t) := h.local_sq.scale _

lemma Gas.normalized_mass (h : Gas H₀ f) (ht : 0 < t) (he : baseH f = ENNReal.ofReal (t^2)) :
    mass2 (normalized f t) = 1 := by
  rw [baseH,h.local_sq.cost] at he
  have hm := (ENNReal.ofReal_eq_ofReal_iff (mass2_nn _) (sq_nonneg _)).mp he
  unfold normalized
  rw [mass2_scale,hm,← mul_pow,inv_mul_cancel₀ ht.ne',one_pow]

@[fun_prop] lemma normalizedPair_meas (h : Measurable f) (t : ℝ) :
    Measurable (normalizedPair f t) := by
  unfold normalizedPair tensor2; have := fluctPair_meas h; fun_prop

lemma normalizedPair_expand (h : Gas H₀ f) (ht : 0 < t) :
    normalizedPair f t - variation (normalized f t) anchorM =
      fun p => t * tensor2 (normalized f t) (normalized f t) p := by
  ext p
  simp only [Pi.sub_apply,variation,Pi.add_apply,normalized,normalizedPair,localRoot,
    tensor2,anchorM,fluctPair,fluct,Real.sqrt_mul (h.pos _),Real.sqrt_mul (maxwell_pos _).le,
    deviation]
  field_simp
  ring

lemma normalizedPair_cost (h : Gas H₀ f) (ht : 0 < t) (he : baseH f = ENNReal.ofReal (t^2)) :
    sqCost (normalizedPair f t - variation (normalized f t) anchorM) = baseH f := by
  have hu := h.normalized_sq t
  rw [normalizedPair_expand h ht,((hu.tensor hu).scale _).cost,mass2_scale,mass2_tensor,
    h.normalized_mass ht he,mul_one,mul_one,he]

lemma normalizedPair_spin (f : Vel d → ℝ) (t γ : ℝ) (Q : Iso d) :
    spinCost (kinetic γ) (normalizedPair f t) Q ≤ ENNReal.ofReal (t⁻¹^2) *
      spinCost (kinetic γ) (fluctPair f) Q := by
  rw [spinCost,spinCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro p
  dsimp only [deltaSq,normalizedPair]
  rw [bell_collide,← mul_sub,← mul_sub,mul_left_comm (ENNReal.ofReal _)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [mul_pow,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  have hh : tensor2 bell bell p ≤ 1 :=
    mul_le_one₀ (bell_one _) (bell_pos _).le (bell_one _)
  have hp : 0 ≤ tensor2 bell bell p := mul_nonneg (bell_pos _).le (bell_pos _).le
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hp hh))

end P23081.V3

