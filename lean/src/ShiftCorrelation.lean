import SquareOps
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

section Translation
variable {E : Type*} [MeasureSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [Measure.IsAddRightInvariant (volume : Measure E)] {u v : E → ℝ}

def slide (h : E) (u : E → ℝ) (x : E) := u (x+h)
def corr (u : E → ℝ) (h : E) := pair2 (slide h u) u

lemma SqInt.slide (hu : SqInt u) (h : E) : SqInt (V3.slide h u) :=
  hu.pull (measurePreserving_add_right _ h)

lemma mass2_slide (u : E → ℝ) (h : E) : mass2 (slide h u) = mass2 u :=
  integral_add_right_eq_self (fun x => (u x)^2) h

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
@[simp] lemma slide_zero (u : E → ℝ) : slide 0 u = u := by ext; simp [slide]
omit [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
@[simp] lemma corr_zero (u : E → ℝ) : corr u 0 = mass2 u := by simp [corr,pair2_self]
lemma corr_neg (u : E → ℝ) (h : E) : corr u (-h) = corr u h := by
  unfold corr pair2
  rw [← integral_add_right_eq_self (fun x => slide (-h) u x*u x) h]
  simp only [slide,add_neg_cancel_right,mul_comm]

omit [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma corr_nonneg (h : ∀ x, 0 ≤ u x) (x : E) : 0 ≤ corr u x :=
  integral_nonneg fun _ => mul_nonneg (h _) (h _)

lemma SqInt.corr_bound (hu : SqInt u) (h : E) : |corr u h| ≤ mass2 u := by
  refine ((hu.slide h).cauchy hu).trans ?_
  rw [mass2_slide,← sq,sq_sqrt (mass2_nn _)]

lemma SqInt.translate_diff (hu : SqInt u) (h : E) :
    mass2 (V3.slide h u-u) = 2 * (mass2 u - corr u h) := by
  rw [mass2_sub (hu.slide h) hu,mass2_slide,corr]
  ring

lemma slide_adjoint (u v : E → ℝ) (h : E) :
    pair2 (slide h u) v = pair2 u (slide (-h) v) := by
  unfold pair2
  rw [← integral_add_right_eq_self (fun x => u x * slide (-h) v x) h]
  simp [slide]
end Translation

def tensor2 (u v : Vel d → ℝ) (p : Phase d) := u p.1 * v p.2
variable {u v : Vel d → ℝ}

theorem SqInt.tensor (hu : SqInt u) (hv : SqInt v) : SqInt (tensor2 u v) := by
  refine ⟨(hu.meas.comp measurable_fst).mul (hv.meas.comp measurable_snd),?_⟩
  simp only [tensor2,mul_pow]
  exact hu.int.mul_prod hv.int

theorem mass2_tensor (u v : Vel d → ℝ) : mass2 (tensor2 u v) = mass2 u * mass2 v := by
  simp only [tensor2,mass2,mul_pow]
  exact integral_prod_mul (fun x => u x ^ 2) (fun y => v y ^ 2)

lemma pair2_tensor (u v w y : Vel d → ℝ) :
    pair2 (tensor2 u v) (tensor2 w y) = pair2 u w * pair2 v y := by
  unfold pair2
  simp_rw [tensor2,mul_mul_mul_comm (u _) (v _) (w _) (y _)]
  exact integral_prod_mul (fun x => u x * w x) (fun x => v x * y x)

lemma slide_tensor (u v : Vel d → ℝ) (p : Phase d) :
    slide p (tensor2 u v) = tensor2 (slide p.1 u) (slide p.2 v) := rfl

lemma corr_tensor (u v : Vel d → ℝ) (p : Phase d) :
    corr (tensor2 u v) p = corr u p.1 * corr v p.2 :=
  pair2_tensor (slide p.1 u) (slide p.2 v) u v

end P23081.V3

