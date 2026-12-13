import Invariant
import Hemisphere
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

def PairInvariant (g : R3 → ℝ) : Prop :=
  ∀ c u v : R3, ‖u‖ = ‖v‖ → g (c+u)+g (c-u) = g (c+v)+g (c-v)

theorem normalVector (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    ∃ y : R3, ‖y‖ = r ∧ inner ℝ x y = 0 := by
  refine ⟨r • reflectIso (‖x‖ • sphereDir 0 0 - x) (sphereDir (π/2) 0),?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hr,LinearIsometryEquiv.norm_map,sphereUnit,mul_one]
  rw [real_inner_smul_right,frameDot,cos_pi_div_two,mul_zero,mul_zero]

theorem PairInvariant.rectangle (hg : PairInvariant g) (c : R3) (ho : inner ℝ x y = 0) :
    g (c+x+y)+g c = g (c+x)+g (c+y) := by
  have hn : ‖x+y‖ = ‖x-y‖ := by
    nlinarith [norm_add_sq_real x y,norm_sub_sq_real x y,norm_nonneg (x+y),norm_nonneg (x-y)]
  let a := (1/2:ℝ) • (x+y)
  let b := (1/2:ℝ) • (x-y)
  have he := hg (c+a) a b (by unfold a b; rw [norm_smul,norm_smul,hn])
  rwa [show c+a+a = c+x+y by unfold a; module,add_sub_cancel_right,
    show c+a+b = c+x by unfold a b; module,
    show c+a-b = c+y by unfold a b; module] at he

theorem PairInvariant.central (hg : PairInvariant g) (c x : R3) :
    g (c+x)+g (c-x)-2*g c = g x+g (-x)-2*g 0 := by
  obtain ⟨y,hy,ho⟩ := normalVector c (norm_nonneg x)
  have he := hg 0 x y hy.symm
  have ha := hg.rectangle 0 ho
  have hb := hg.rectangle 0 (show inner ℝ c (-y) = 0 by rw [inner_neg_right,ho,neg_zero])
  simp only [zero_add,zero_sub,← sub_eq_add_neg] at he ha hb
  linarith [hg c x y hy.symm]
end P23081
