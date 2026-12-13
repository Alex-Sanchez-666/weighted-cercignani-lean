import CollisionRadial
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

theorem PairInvariant.evenPart (hg : PairInvariant g) (hc : Continuous g) (x : R3) :
    g x + g (-x) - 2*g 0 = radialEven g 1 * ‖x‖^2 := by
  rw [← hg.radial x]
  refine positiveAddLinear (by unfold radialEven; fun_prop) ?_ _ (sq_nonneg _)
  intro a b ha hb
  obtain ⟨u,hu,_⟩ := normalVector 0 (sqrt_nonneg a)
  obtain ⟨v,hv,ho⟩ := normalVector u (sqrt_nonneg b)
  have he : ‖u‖^2 = a := by rw [hu,sq_sqrt ha]
  have hf : ‖v‖^2 = b := by rw [hv,sq_sqrt hb]
  have hi : ‖u+v‖^2 = a+b := by rw [norm_add_sq_real,he,hf,ho]; ring
  have hp := hg.rectangle 0 ho
  have hq := hg.rectangle 0 (show inner ℝ (-u) (-v) = 0 by simp [ho])
  simp only [zero_add] at hp hq
  rw [← hi,← he,← hf,hg.radial,hg.radial,hg.radial,neg_add]
  linarith

theorem PairInvariant.classify (hg : PairInvariant g) (hc : Continuous g) :
    ∃ a : Coeff, g = mode a := by
  let k := radialEven g 1/2
  let f := fun x : R3 => g x - g 0 - k*‖x‖^2
  have hz : f 0 = 0 := by simp [f]
  have hh (c x : R3) : f (c+x) + f (c-x) = 2*f c := by
    unfold f k
    rw [norm_add_sq_real,norm_sub_sq_real]
    linarith only [hg.central c x,hg.evenPart hc x]
  have hn (x : R3) : f (-x) = -f x := by
    have he := hh 0 x
    rw [zero_add,zero_sub,hz] at he
    linarith
  let F : R3 →+ ℝ := {
    toFun := f
    map_zero' := hz
    map_add' := by
      intro x y
      have he := hh y x
      rw [add_comm y x,← neg_sub x y,hn] at he
      linarith [hh x y] }
  have hF : Continuous F := by change Continuous f; unfold f; fun_prop
  let b := (InnerProductSpace.toDual ℝ R3).symm (F.toRealLinearMap hF)
  refine ⟨(g 0,b,k),?_⟩
  funext x
  have he : inner ℝ b x = f x := InnerProductSpace.toDual_symm_apply
  change g x = g 0 + inner ℝ b x + k*‖x‖^2
  rw [he]
  unfold f
  ring

theorem modePairInvariant (a : Coeff) : PairInvariant (mode a) := by
  intro c x y h
  unfold mode
  simp only [inner_add_right,inner_sub_right,norm_add_sq_real,norm_sub_sq_real,h]
  ring
end P23081
