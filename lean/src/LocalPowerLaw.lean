import MomentPacket
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure Mild (γ : ℝ) (P : ℝ → ℝ) : Prop extends Profile P where
  small : ∃ T : ℝ, 1 ≤ T ∧ ∀ r, 0 ≤ r → r ≤ 1 → P r ≤ T * r^γ

variable {q b : Kernel} {s γ η : ℝ}

lemma Charge.mild (a : AngularFamily d b) (ha : SecondBound d b) (h : Charge d b q)
    (hz : ∀ θ, q 0 θ = 0) (hp : Profile (rawQ d b q γ)) :
    Mild γ (rawQ d b q γ) := by
  obtain ⟨T,ht,hu⟩ := ha
  refine ⟨hp,⟨max 1 T,le_max_left _ _,?_⟩⟩
  intro r hr hr'
  rcases hr.eq_or_lt with hh|hh
  · subst r
    have he : q 0 = fun _ => 0 := funext hz
    rw [rawQ,he,integral_zero,mul_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
  have hi := integral_mono (h.int a hh) ((a.each r hh).second.const_mul (r^2))
    (fun _ => h.upper hh)
  rw [integral_const_mul] at hi
  rw [rawQ,mul_comm _ (r^γ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hi.trans ((mul_le_of_le_one_left (a.each r hh).nonzero.le
    (pow_le_one₀ hr hr')).trans ((hu r hh).trans (le_max_right _ _)))

def spur (γ r : ℝ) := exp 1 * (r^γ * exp (-1*r^2))
lemma spur_nonneg (γ : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ spur γ r := by
  unfold spur; positivity

lemma spur_small (γ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) : r^γ ≤ spur γ r := by
  rw [spur,mul_left_comm,← Real.exp_add]
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by nlinarith))

lemma AngularFamily.mild_K (a : AngularFamily d b) (ha : SecondBound d b) (h : Profile (rawK d b γ)) :
    Mild γ (rawK d b γ) :=
  Charge.mild a ha (log_charge d b) (fun θ => by simp) h

lemma AngularFamily.mild_Q (a : AngularFamily d b) (ha : SecondBound d b) (he : 0 < η)
    (h : Profile (rawQ d b (momentCost η) γ)) :
    Mild γ (rawQ d b (momentCost η) γ) :=
  Charge.mild a ha (moment_charge d b η)
    (fun θ => by simp [momentCost,Real.zero_rpow he.ne']) h

end P23081.V3

