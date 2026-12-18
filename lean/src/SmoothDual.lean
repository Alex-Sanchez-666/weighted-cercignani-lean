import QuadTests
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def pairTest (t : ℝ) (f q : Vel d → ℝ) (p : Phase d) :=
  f p.1 * maxwell p.2 * q (p.2+t • p.1)

theorem dual_smooth {t : ℝ} {f q : Vel d → ℝ} (h : Integrable (pairTest t f q)) :
    Integrable (fun x => smoothG t f x * q x) ∧
    (∫ x, smoothG t f x * q x) = ∫ p, pairTest t f q p := by
  let T : Phase d ≃ᵐ Phase d := {
    toFun := fun p => (p.1,p.2-t • p.1)
    invFun := fun p => (p.1,p.2+t • p.1)
    left_inv := fun p => by simp
    right_inv := fun p => by simp
    measurable_toFun := by change Measurable (fun p : Phase d => (p.1,p.2-t • p.1)); fun_prop
    measurable_invFun := by change Measurable (fun p : Phase d => (p.1,p.2+t • p.1)); fun_prop }
  have hT : MeasurePreserving T := by
    exact (MeasurePreserving.id (volume : Measure (Vel d))).skew_product
      (μc:=volume) (μd:=volume) (g:=fun v w => w-t • v) (by unfold uncurry; fun_prop)
      (Eventually.of_forall fun v => by
        simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-(t • v))).map_eq)
  have hi := hT.integrable_comp_of_integrable h
  have he (x : Vel d) : (∫ v, (pairTest t f q ∘ T) (v,x)) = smoothG t f x * q x := by
    change (∫ v, f v * maxwell (x-t • v) * q (x-t • v+t • v)) = _
    simp only [smoothG,sub_add_cancel,integral_mul_const]
  constructor
  · simp_rw [← he]
    exact hi.integral_prod_right
  simp_rw [← he]
  rw [← integral_prod_symm _ hi]
  exact hT.integral_comp' _

end P23081.V3

