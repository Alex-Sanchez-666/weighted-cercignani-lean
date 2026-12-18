import ProductionBudget
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {B : Kernel} {f g h j : Vel d → ℝ} {x y z a : ℝ}

lemma PairBudget.square [NeZero d] (hB : Measurable (uncurry B)) (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (ha : 0 ≤ a)
    (gg : PairBudget B f g g x) (gh : PairBudget B f g h y)
    (hg' : PairBudget B f h g y) (hh' : PairBudget B f h h z) :
    PairBudget B f (g+a • h) (g+a • h) (x + 2*a*y + a^2*z) := by
  have hm : Measurable (a • h) := by exact measurable_const.mul hh
  have hl := gg.right (gh.sright ha) hB hf hg hg hm
  have hr := hg'.right (hh'.sright ha) hB hf hh hg hm
  have hu := hl.left (hr.sleft ha) hB hf hg hm (hg.add hm)
  exact hu.mono (le_of_eq (by ring))

def trio (g h j : Vel d → ℝ) (a : ℝ) := g + a • (h + j)

lemma trio_cost [NeZero d] (hB : Measurable (uncurry B)) (hf : Measurable f)
    (hp : ∀ v, 0 < f v) (he : f = trio g h j a)
    (hg : Measurable g) (hh : Measurable h) (hj : Measurable j)
    (ha : 0 ≤ a) (hu : a ≤ 1)
    (gg : PairBudget B f g g x) (gh : PairBudget B f g h y) (gj : PairBudget B f g j y)
    (hg' : PairBudget B f h g y) (jg : PairBudget B f j g y)
    (hh' : PairBudget B f h h z) (jj : PairBudget B f j j z)
    (jh : PairBudget B f j h y) (hj' : PairBudget B f h j y) :
    diss B f ≤ ENNReal.ofReal (x + 6*a*y + 2*a^2*z) := by

  have hu₁ := hh'.right hj' hB hf hh hh hj
  have hu₂ := jh.right jj hB hf hj hh hj
  have ho := hu₁.left hu₂ hB hf hh hj (hh.add hj)
  have hb := PairBudget.square hB hf hg (hh.add hj) ha gg
    (gh.right gj hB hf hg hh hj) (hg'.left jg hB hf hh hj hg) ho
  have hm : PairBudget B f f f (x + 6*a*y + 2*a^2*z) := by
    have hv := hb.mono (show x + 2*a*(y+y) + a^2*(z+y+(y+z)) ≤ x + 6*a*y + 2*a^2*z by
      nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) gh.1])
    change PairBudget B f (trio g h j a) (trio g h j a) _ at hv
    rw [← he] at hv
    exact hv
  exact (diss_debit hB hf hp).trans hm.2

end P23081.V3

