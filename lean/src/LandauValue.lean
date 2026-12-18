import LandauUnique
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Density d} {H : LandField d} {γ : ℝ}

def upperCost (H : LandField d) (p : Phase d) :=
  ∑ i, ∑ j, if i < j then ENNReal.ofReal ((H i j p)^2) else 0

lemma LandRep.half {F : Phase d → ℝ} (h : LandRep F H) (p : Phase d) :
    fieldCost H p = 2 * upperCost H p := by
  let z := fun i j => if i < j then ENNReal.ofReal ((H i j p)^2) else 0
  have he (i j) : ENNReal.ofReal ((H i j p)^2) = z i j + z j i := by
    rcases lt_trichotomy i j with h₁|h₁|h₁
    · simp [z,h₁,not_lt.mpr h₁.le]
    · subst j
      have hx : H i i p = 0 := by linarith [h.skew i i p]
      simp [z,hx]
    · rw [h.skew i j p,neg_sq]
      simp [z,h₁,not_lt.mpr h₁.le]
  unfold fieldCost
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => z j i),two_mul]
  rfl

theorem LandRep.integral (h : LandRep (rootPair f) H) (γ : ℝ) :
    landau γ f = ∫⁻ p, kinetic γ (radius p) * upperCost H p := by
  rw [h.value,landCost]
  simp_rw [h.half,mul_left_comm (kinetic _ _) 2]
  rw [lintegral_const_mul' _ _ (by finiteness),mul_comm,ENNReal.mul_div_cancel_right
    (by norm_num) (by finiteness)]

lemma landau_inf (h : ¬ ∃ H, LandRep (rootPair f) H) (γ : ℝ) :
    landau γ f = ⊤ := by
  push Not at h
  simp [landau,h]

end P23081.V3

