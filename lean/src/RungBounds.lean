import LayerMass
import PhiFloor
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def Located (R : ℝ) (g : Vel d → ℝ) :=
  ∀ x, g x ≠ 0 → R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R

def rungs (R : ℝ) (N : ℕ) (i : Fin N) := R+i.val

variable {R K : ℝ} {N : ℕ}

theorem rungs_one (hr : 1 ≤ R) (i : Fin N) : 1 ≤ rungs R N i :=
  hr.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem rungs_sep (hr : 1 ≤ R) (N : ℕ) : Separated (rungs R N) := by
  intro i j hij
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  unfold rungs
  nlinarith [Nat.cast_nonneg (α:=ℝ) i.val]

lemma rungs_ann (hr : 1 ≤ R) (hn : (N:ℝ) ≤ R) {x : R3} {i : Fin N}
    (h : x ∈ ann (rungs R N i)) : R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R := by
  have h₁ : R ≤ rungs R N i := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₂ : rungs R N i + 1 ≤ 2*R := by
    have hi : (i.val:ℝ)+1 ≤ N := by exact_mod_cast (show i.val + 1 ≤ N from i.isLt)
    unfold rungs; linarith
  constructor <;> nlinarith [h.1,h.2,norm_nonneg x]

lemma rungs_located (hr : 1 ≤ R) (hn : (N:ℝ) ≤ R) (a : Fin N → ℝ) (K : ℝ) :
    Located R (mix (rungs R N) a) ∧ Located R (layout K (rungs R N) a) := by
  constructor
  · intro x hx
    by_contra h
    apply hx
    apply Finset.sum_eq_zero; intro i _
    have he : shell plateau (rungs R N i) x = 0 := by
      by_contra he; exact h (rungs_ann hr hn (i:=i) (plateauSupport he))
    rw [he,mul_zero]
  intro x hx
  by_contra h
  apply hx
  unfold layout
  rw [Finset.sum_eq_zero,mul_zero]
  intro i _
  have he : x ∉ ann (rungs R N i) := fun he => h (rungs_ann hr hn he)
  rw [marks,indicator_of_notMem he,mul_zero]

end P23081.V3

