import SpatialPhysical
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}

theorem spatialFree (l r t : ℝ) (x : GasTuple s) :
    spatialBase l r (freeTrack t x r) = spatialBase l t x := by
  simpa [blended] using blendedFree l 0 r t x

theorem CloudWindow.spatialCoarse (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (z : GasState) : gasSection f t z ≤ spatialRadius * exp (-decay (spatialSlope*t)*(1+‖z.2‖^2)) := by
  have hh : gasSection f t z ≤ gasRadius * exp (-decay t*cloudY t z.1 z.2) :=
    (le_abs_self _).trans (hw.mild.control.bound t ht z.1 z.2)
  have he : -decay t * cloudY t z.1 z.2 ≤ 3/8 + -decay (spatialSlope*t)*(1+‖z.2‖^2) := by
    have h₁ : 1 ≤ spatialSlope := le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans spatialRadiusOne)) treeRateNonneg)
    have h₂ := le_mul_of_one_le_left ht.1 h₁
    have h₃ : 0 ≤ decay t := by linarith [decayLower (ht.2.trans hw.time.small)]
    have h₄ := mul_nonneg h₃ (sq_nonneg ‖z.1-t • z.2‖)
    unfold cloudY
    unfold decay at h₄ ⊢
    linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖z.2‖),ht.1]
  refine hh.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) gasRadiusPos.le).trans ?_)
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans treeRadiusOne)) (exp_pos _).le

theorem CloudWindow.spatialProduct (hw : CloudWindow h T e A B f)
    (hl : l ∈ Icc 0 (3/2:ℝ)) (hb : ∀ v, perturb h e v ≤ l)
    (ht : t ∈ Icc 0 T) (hu : t ≤ spatialWindow) (x : GasTuple s) :
    |tupleDensity f t x| ≤ growing (spatialBase l t x) (treeEnergy x) t := by
  let D : TreeDomain := fun _ _ => univ
  have hs : SpatialStep D (productField f) 0 l t := by
    intro m r hr z _
    refine Or.inr ⟨freeTrack r z,?_,?_⟩
    · rw [hw.zeroHierarchy ⟨hr.1,hr.2.trans ht.2⟩]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [productField,abs_of_pos (hw.tuplePositive (left_mem_Icc.mpr hw.time.pos.le) _)]
      exact (hw.spatialStart hb _).trans_eq (spatialFree l 0 r z)
    exact Eventually.of_forall fun b => ⟨rfl,(spatialFree l b r z).le,fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => mem_univ _⟩
  refine hs.limit le_rfl hl hu ?_ (right_mem_Icc.mpr ht.1) (mem_univ x)
  intro m r hr z _
  have ha : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
  rw [productField,abs_of_pos (hw.tuplePositive ha z),one_mul]
  have hh := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => (show 0 ≤ gasSection f r (z i) from hw.mild.nonneg r ha _ _))
    (fun i _ => hw.spatialCoarse ha (z i))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← exp_sum,← Finset.mul_sum] at hh
  exact hh
end P23081
