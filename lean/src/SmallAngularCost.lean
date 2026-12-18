import KickShape
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def singularPart (F : ℝ → ℝ) (ν s θ : ℝ) := θ^(-1-ν) * F (s*θ)
def modelCost (F : ℝ → ℝ) (ν s u : ℝ) := ∫ θ in Ioc 0 u, singularPart F ν s θ
def lowCost (ν s u : ℝ) := s^2 * (u^(2-ν)/(2-ν))

variable {F : ℝ → ℝ} {ν s t u θ : ℝ}

lemma second_low (hθ : 0 < θ) (ν s : ℝ) :
    θ^(-1-ν) * (s*θ)^2 = s^2 * θ^(1-ν) := by
  rw [mul_pow,mul_left_comm,← Real.rpow_two θ,← Real.rpow_add hθ]
  ring_nf

lemma low_integral (hn : ν < 2) (hu : 0 ≤ u) :
    (∫ θ : ℝ in Ioc 0 u, s^2 * θ^(1-ν)) = lowCost ν s u := by
  have he : 1-ν+1 = 2-ν := by ring
  rw [integral_const_mul,← intervalIntegral.integral_of_le hu,integral_rpow (Or.inl (by linarith)),
    he,Real.zero_rpow (by linarith),sub_zero]
  rfl

lemma low_int (hn : ν < 2) (hu : 0 ≤ u) :
    IntegrableOn (fun θ : ℝ => θ^(1-ν)) (Ioc 0 u) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

lemma KickShape.singular_pos (h : KickShape F) (ν s : ℝ) (hθ : 0 < θ) :
    0 ≤ singularPart F ν s θ :=
  mul_nonneg (Real.rpow_nonneg hθ.le _) (h.nonneg _)

lemma KickShape.singular_le (h : KickShape F) (ν s : ℝ) (hθ : 0 < θ) :
    singularPart F ν s θ ≤ s^2 * θ^(1-ν) := by
  rw [← second_low hθ]
  exact mul_le_mul_of_nonneg_left (h.upper _) (by positivity)

lemma KickShape.singular_int (h : KickShape F) (hn : ν < 2) (s : ℝ) (hu : 0 ≤ u) :
    IntegrableOn (singularPart F ν s) (Ioc 0 u) := by
  have hm := h.meas
  apply ((low_int hn hu).const_mul (s^2)).mono' (by unfold singularPart; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  rw [Real.norm_eq_abs,abs_of_nonneg (h.singular_pos ν s hθ.1)]
  exact h.singular_le ν s hθ.1

lemma KickShape.low_upper (h : KickShape F) (hn : ν < 2) (s : ℝ) (hu : 0 ≤ u) :
    modelCost F ν s u ≤ lowCost ν s u := by
  rw [← low_integral hn hu]
  exact setIntegral_mono_on (h.singular_int hn s hu) ((low_int hn hu).const_mul _)
    measurableSet_Ioc (fun _ hx => h.singular_le ν s hx.1)

lemma KickShape.low_lower (h : KickShape F) (hn : ν < 2) (hs : 0 < s) (hu : 0 ≤ u)
    (hv : u ≤ 1/s) :
    lowCost ν s u ≤ 2*modelCost F ν s u := by
  rw [← low_integral hn hu,modelCost,← integral_const_mul]
  apply setIntegral_mono_on ((low_int hn hu).const_mul _) ((h.singular_int hn s hu).const_mul _)
    measurableSet_Ioc
  intro x hx
  have hp := hx.1
  have hi : s*x ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hs).mp (hx.2.trans hv)
  have hh := h.lower (s*x)
  rw [countKick,min_eq_right (pow_le_one₀ (by positivity) hi)] at hh
  rw [← second_low hp,singularPart,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end P23081.V3

