import Nonlinear
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Real Set Filter Topology
namespace P23081

noncomputable def envelope (ν a t : ℝ) := min 1 ((a*t)^2) * t^(-1-ν)

theorem envNonneg {t : ℝ} (ht : 0 < t) (ν a : ℝ) : 0 ≤ envelope ν a t := by
  unfold envelope; positivity

theorem envUnit {ν : ℝ} (hν : 0 < ν) (h₂ : ν < 2) :
    IntegrableOn (envelope ν 1) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (show -1 < 1-ν by linarith)
    apply ((integrableOn_Ioc_iff_integrableOn_Ioo (f := fun t : ℝ => t^(1-ν))).mpr hi).congr_fun
      _ measurableSet_Ioc
    intro t ht
    have ht' : 0 < t := ht.1
    unfold envelope
    rw [one_mul,min_eq_right (by nlinarith [ht.2] : t^2 ≤ 1),
      show t^2 = t^(2:ℝ) by norm_cast,← rpow_add ht']
    ring_nf
  · apply (integrableOn_Ioi_rpow_of_lt (show -1-ν < -1 by linarith) zero_lt_one).congr_fun
      _ measurableSet_Ioi
    intro t ht
    have ht' : 1 < t := ht
    simp [envelope,min_eq_left (by nlinarith : 1 ≤ t^2)]

theorem envScale {ν a : ℝ} (hν : 0 < ν) (h₂ : ν < 2) (ha : 0 ≤ a) :
    IntegrableOn (envelope ν a) (Ioi 0) ∧
    (∫ t in Ioi 0, envelope ν a t) = a^ν * (∫ t in Ioi 0, envelope ν 1 t) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have hz : envelope ν 0 = fun _ => 0 := by ext t; simp [envelope]
    rw [hz,zero_rpow hν.ne', zero_mul]
    exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  have he : envelope ν a =ᵐ[volume.restrict (Ioi 0)]
      fun t => a^(1+ν) * envelope ν 1 (a*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    unfold envelope
    rw [one_mul,mul_rpow h.le ht'.le,show -1-ν = -(1+ν) by ring,rpow_neg h.le,
      mul_left_comm (a^(1+ν)),← mul_assoc (a^(1+ν)),mul_inv_cancel₀ (rpow_pos_of_pos h _).ne',one_mul]
  rw [IntegrableOn,integrable_congr he,integral_congr_ae he]
  constructor
  · have hi := (integrableOn_Ioi_comp_mul_left_iff (envelope ν 1) 0 h).mpr
      (by simpa using envUnit hν h₂)
    exact hi.const_mul _
  · rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ h,mul_zero,smul_eq_mul,
      rpow_add h,rpow_one]
    field_simp
end P23081
