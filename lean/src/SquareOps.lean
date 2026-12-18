import QuadraticMass
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {E : Type*} [MeasureSpace E] {u v w : E → ℝ}

lemma pair2_self (u : E → ℝ) : pair2 u u = mass2 u := by simp [pair2,mass2,sq]
lemma pair2_comm (u v : E → ℝ) : pair2 u v = pair2 v u := by simp [pair2,mul_comm]
lemma pair2_add (hu : SqInt u) (hv : SqInt v) (hw : SqInt w) :
    pair2 (u+v) w = pair2 u w + pair2 v w := by
  simp only [pair2,Pi.add_apply,add_mul,integral_add (hu.prod_int hw) (hv.prod_int hw)]
lemma pair2_sub (hu : SqInt u) (hv : SqInt v) (hw : SqInt w) :
    pair2 (u-v) w = pair2 u w - pair2 v w := by
  simp only [pair2,Pi.sub_apply,sub_mul,integral_sub (hu.prod_int hw) (hv.prod_int hw)]
lemma mass2_sub (hu : SqInt u) (hv : SqInt v) :
    mass2 (u-v) = mass2 u + mass2 v - 2 * pair2 u v := by
  rw [← hu.dist_sq hv,dist_eq_norm,norm_sub_sq_real,hu.inner hv,hu.norm_sq,hv.norm_sq]
  ring

lemma mass2_add (hu : SqInt u) (hv : SqInt v) :
    mass2 (u+v) = mass2 u + mass2 v + 2 * pair2 u v := by
  rw [← (hu.add hv).norm_sq,show (hu.add hv).vec = hu.vec + hv.vec from rfl,norm_add_sq_real,
    hu.inner hv,hu.norm_sq,hv.norm_sq]
  ring

lemma mass2_scale (u : E → ℝ) (c : ℝ) : mass2 (fun x => c*u x) = c^2 * mass2 u := by
  simp only [mass2,mul_pow,integral_const_mul]

lemma mass2_add_le (hu : SqInt u) (hv : SqInt v) :
    mass2 (u+v) ≤ 2*(mass2 u+mass2 v) := by
  linarith [mass2_add hu hv,mass2_sub hu hv,mass2_nn (u-v)]

lemma mass2_sub_le (hu : SqInt u) (hv : SqInt v) :
    mass2 (u-v) ≤ 2*(mass2 u+mass2 v) := by
  linarith [mass2_add hu hv,mass2_sub hu hv,mass2_nn (u+v)]

lemma mass2_triangle (hu : SqInt u) (hv : SqInt v) (hw : SqInt w) :
    mass2 (u-w) ≤ 2*(mass2 (u-v)+mass2 (v-w)) := by
  simpa only [sub_add_sub_cancel] using mass2_add_le (hu.sub hv) (hv.sub hw)

end P23081.V3

