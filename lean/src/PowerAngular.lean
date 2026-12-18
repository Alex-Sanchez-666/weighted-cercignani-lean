import PolarField
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def nearBound (d : ℕ) (b : ℝ → ℝ) (ν u c C : ℝ) :=
  ∀ θ ∈ Ioc (0:ℝ) u, c * θ^(-1-ν) ≤ polarWeight d b θ ∧
    polarWeight d b θ ≤ C * θ^(-1-ν)

structure PowerAngular (d : ℕ) (b : ℝ → ℝ) (ν : ℝ) : Prop extends Angular d b where
  range : 0 ≤ ν ∧ ν < 2
  near : ∃ u c C : ℝ, 0 < u ∧ u ≤ 1 ∧ 0 < c ∧ 0 < C ∧ nearBound d b ν u c C

variable {b F : ℝ → ℝ} {s u ν c C : ℝ}

lemma front_interval : (1:ℝ) ≤ π/2 := by
  have h : |sin (π/2)| ≤ |π/2| := Real.abs_sin_le_abs
  rwa [sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at h

lemma interval_front (hu : u ≤ 1) : Ioc (0:ℝ) u ⊆ front :=
  Ioc_subset_Ioc_right (hu.trans front_interval)

lemma compare_low (hf : KickShape F) (h : Angular d b) (s : ℝ)
    (hu : 0 ≤ u) (ht : u ≤ 1) (hn : ν < 2)
    (hc : ∀ θ ∈ Ioc (0:ℝ) u, c * θ^(-1-ν) ≤ polarWeight d b θ) :
    c * modelCost F ν s u ≤ angularValue (beta d b) F s := by
  rw [angular_field h,modelCost,← integral_const_mul]
  have hi := hf.polar h s
  apply le_trans _ (setIntegral_mono_set hi (hf.polar_nonneg h s)
    (Eventually.of_forall (fun _ hx => interval_front ht hx)))
  apply setIntegral_mono_on ((hf.singular_int hn s hu).const_mul _)
    (hi.mono_set (interval_front ht)) measurableSet_Ioc
  intro θ hx
  rw [singularPart,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc θ hx) (hf.nonneg _)

def secondMass (d : ℕ) (b : ℝ → ℝ) := ∫ θ in front, polarWeight d b θ * θ^2

lemma Angular.mass_int (h : Angular d b) :
    IntegrableOn (fun θ => polarWeight d b θ * θ^2) front :=
  (polar_int_iff d h.meas h.nonneg _).mp h.second

lemma Angular.mass_strict (h : Angular d b) : 0 < secondMass d b := by
  have hh := h.nonzero
  rw [polar_int_eq d h.meas h.nonneg] at hh
  exact hh

lemma compare_high (hf : KickShape F) (h : Angular d b) (s : ℝ)
    (hu : 0 < u) (ht : u ≤ 1) (hn : ν < 2)
    (hc : ∀ θ ∈ Ioc (0:ℝ) u, polarWeight d b θ ≤ C * θ^(-1-ν))
    {T : ℝ} (hT : 0 ≤ T) (hb : ∀ θ ∈ front, F (s*θ) ≤ T) :
    angularValue (beta d b) F s ≤ C * modelCost F ν s u + (T/u^2)*secondMass d b := by
  have hi := hf.polar h s
  have hh := ht.trans front_interval
  have hl : Ioc u (π/2) ⊆ front := Ioc_subset_Ioc_left hu.le
  rw [angular_field h,front,split_Ioc hi hu.le hh,modelCost,← integral_const_mul]
  apply add_le_add
  · apply setIntegral_mono_on (hi.mono_set (interval_front ht))
      ((hf.singular_int hn s hu.le).const_mul _) measurableSet_Ioc
    intro θ hx
    rw [singularPart,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc θ hx) (hf.nonneg _)
  have hm := h.mass_int
  apply le_trans _ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hm
    ((ae_restrict_mem front_meas).mono fun θ hx =>
      mul_nonneg (weight_pos h.nonneg d hx) (sq_nonneg _))
    (Eventually.of_forall (fun _ hx => hl hx))) (by positivity : 0 ≤ T/u^2))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hi.mono_set hl) ((hm.mono_set hl).const_mul _)
    measurableSet_Ioc
  intro θ hx
  rw [polarField,mul_left_comm (T/u^2)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos h.nonneg d (hl hx))
  exact (hb θ (hl hx)).trans (by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hx.1.le _) hT)

end P23081.V3

