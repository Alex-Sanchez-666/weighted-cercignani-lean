import ProductThresholds
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def lowerKernel (B B' : Kernel) (c : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ θ : ℝ, 0 < θ → θ ≤ π → c*B r θ ≤ B' r θ

def sameOrder (B B' : Kernel) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ lowerKernel B B' c ∧ lowerKernel B' B C

variable {B B' : Kernel} {c : ℝ} {f : Vel d → ℝ}

lemma no_turn {p : Pair d} (h : arc p ≤ 0) : p.1 = p.2 := by
  have hi := Real.arccos_eq_zero.mp (le_antisymm h (Real.arccos_nonneg _))
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := norm_sub_sq_real p.1.val p.2.val
  rw [unit_dir,unit_dir] at he
  unfold chord at hi
  nlinarith [sq_nonneg ‖p.1.val-p.2.val‖]

lemma lowerKernel.diss [NeZero d] (h : lowerKernel B B' c) (hc : 0 < c)
    (hb : Measurable (uncurry B)) (hb' : Measurable (uncurry B')) (hf : Measurable f) :
    ENNReal.ofReal c * V3.diss B f ≤ V3.diss B' f := by
  rw [diss_eq,diss_eq,collisions_polar hb (changeLog_meas hf),
    collisions_polar hb' (changeLog_meas hf),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  refine le_trans (lintegral_const_mul_le _ _) (lintegral_mono fun v => ?_)
  refine le_trans (lintegral_const_mul_le _ _) (lintegral_mono fun r => ?_)
  refine le_trans (lintegral_const_mul_le _ _) (lintegral_mono fun p => ?_)
  dsimp only
  rcases le_or_gt (arc p) 0 with he|he
  · simp [no_turn he,changeLog,jump]
  rw [← mul_assoc,← ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (h r.val r.property _ he (Real.arccos_le_pi _))) (zero_le _)

lemma lowerKernel.controls [NeZero d] {X : Set (Density d)} {W : ℝ → ℝ}
    (h : lowerKernel B B' c) (hc : 0 < c)
    (hb : Measurable (uncurry B)) (hb' : Measurable (uncurry B'))
    (hx : ∀ f ∈ X, Measurable f) (hi : Controls X B W) : Controls X B' W := by
  obtain ⟨a,ha,ha',hh⟩ := hi
  refine ⟨ENNReal.ofReal c*a,ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' ha.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha',?_⟩
  intro f hf
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hh f hf) (zero_le _)).trans (h.diss hc hb hb' (hx f hf))

end P23081.V3

