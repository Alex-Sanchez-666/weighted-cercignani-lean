import PrimitivePair
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {t r : ℝ} {a b u v : ℝ → ℝ}

theorem TimePrimitive.cross (ha : TimePrimitive t a u) (hb : TimePrimitive t b v) :
    IntegrableOn (fun z => u z * b z) (Ioc 0 t) := by
  have hi := (ha.pair hb).1.add (ha.int.mul_const (b 0))
  refine hi.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

theorem TimePrimitive.mul (ha : TimePrimitive t a u) (hb : TimePrimitive t b v) :
    TimePrimitive t (fun r => a r*b r) (fun r => u r*b r+v r*a r) := by
  refine ⟨(ha.cross hb).add (hb.cross ha),?_⟩
  intro r hr
  have h := ha.cut hr
  have k := hb.cut hr
  have he := (h.pair k).2.2
  simp_rw [mul_sub,sub_mul,mul_comm (a _) (v _)] at he
  rw [integral_sub (h.cross k) (h.int.mul_const _),
    integral_sub (k.int.mul_const _) (k.cross h),integral_mul_const,integral_mul_const] at he
  rw [integral_add (h.cross k) (k.cross h)]
  linear_combination -he + b 0 * ha.eqn r hr + a r * hb.eqn r hr

theorem TimePrimitive.product {ι : Type} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℝ → ℝ) (h : ∀ i, TimePrimitive t (f i) (g i)) :
    TimePrimitive t (fun r => ∏ i ∈ S, f i r)
      (fun r => ∑ i ∈ S, g i r * ∏ j ∈ S.erase i, f j r) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact ⟨by simp,by simp⟩
  | @insert i S hi ih =>
    have hh := (h i).mul ih
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,Finset.erase_insert hi]
    have he (r : ℝ) : (∑ k ∈ S, g k r * ∏ j ∈ (insert i S).erase k, f j r) =
        (∑ k ∈ S, g k r * ∏ j ∈ S.erase k, f j r) * f i r := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hki : k ≠ i := by rintro rfl; contradiction
      rw [Finset.erase_insert_of_ne hki.symm,Finset.prod_insert (by simp [hi])]
      ring
    simp_rw [he]
    exact hh
end P23081
