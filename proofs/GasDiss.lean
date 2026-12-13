import GasFloor
open MeasureTheory Real Set Filter
namespace P23081

theorem dissFloor {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    0 ≤ diss a b ∧ diss a b ≤ (b-a)^2/m := by
  have hx := dissBound (show 1/4 ≤ a/m from le_trans (by norm_num) ((one_le_div hm).mpr ha))
    (show 1/4 ≤ b/m from le_trans (by norm_num) ((one_le_div hm).mpr hb))
  have he := diss_scale hm.ne' (a/m) (b/m)
  rw [mul_div_cancel₀ _ hm.ne',mul_div_cancel₀ _ hm.ne'] at he
  rw [he]
  refine ⟨mul_nonneg hm.le hx.1,(mul_le_mul_of_nonneg_left hx.2 hm.le).trans_eq ?_⟩
  field_simp

noncomputable def dissRate (A : ℝ) := (4*gasRadius*A)^2/gasFloor^2
noncomputable def gasDiss (f : GasField) (t : ℝ) (x : R3) (z : Phase) :=
  diss (f t x z.1.1*f t x z.1.2) (f t x (z.1.1+jump z)*f t x (z.1.2-jump z))

theorem CloudWindow.dissUpper {T e A B t : ℝ} {h : R3 → ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3) (z : Phase) :
    0 ≤ gasDiss f t x z ∧ gasDiss f t x z ≤
      dissRate A*e^2*exp (-(1/16)*pairY t x z.1.1 z.1.2) := by
  let v := z.1.1
  let w := z.1.2
  let j := jump z
  let Y := pairY t x v w
  have hel : ‖v+j‖^2+‖w-j‖^2 = ‖v‖^2+‖w‖^2 := elastic_energy v w z.2.1 z.2.2
  have hy : pairY t x (v+j) (w-j) = Y := cloudElastic t x v w j hel
  have hc := cloudBalance t x v w j hel
  have hl := hw.pairFloor ht x (v+j) (w-j)
  rw [hy] at hl
  have hu := hw.pairDeviation ht x (v+j) (w-j)
  rw [hy,hc] at hu
  have hd := dissFloor (mul_pos (pow_pos gasFloorPos 2) (exp_pos _)) (hw.pairFloor ht x v w) hl
  refine ⟨hd.1,hd.2.trans ?_⟩
  have hg : |f t x (v+j)*f t x (w-j) - f t x v*f t x w| ≤
      4*gasRadius*A*e*exp (-(5/16)*Y) := by
    rw [← sub_sub_sub_cancel_right _ _ (freeCloud t x v*freeCloud t x w)]
    exact (abs_sub _ _).trans ((add_le_add hu (hw.pairDeviation ht x v w)).trans_eq
      (by unfold Y; ring))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hh
  refine (div_le_div_of_nonneg_right hh (mul_pos (pow_pos gasFloorPos 2) (exp_pos _)).le).trans_eq ?_
  have he : exp (-(5/16)*Y)^2 = exp (-(9/16)*Y)*exp (-(1/16)*Y) := by
    rw [sq,← exp_add,← exp_add]; ring_nf
  change _ / (gasFloor^2*exp (-(9/16)*Y)) = dissRate A*e^2*exp (-(1/16)*Y)
  rw [mul_pow,he,dissRate]
  have := gasFloorPos
  field_simp
end P23081
