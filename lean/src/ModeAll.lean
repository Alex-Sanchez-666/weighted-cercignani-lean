import RotationBridge
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : Vel d → ℝ} {x y : Vel d}

def PairInvariant (g : Vel d → ℝ) : Prop :=
  ∀ c u v : Vel d, ‖u‖ = ‖v‖ → g (c+u)+g (c-u) = g (c+v)+g (c-v)

theorem normalVector (hd : 2 ≤ d) (x : Vel d) {r : ℝ} (hr : 0 ≤ r) :
    ∃ y : Vel d, ‖y‖ = r ∧ inner ℝ x y = 0 := by
  obtain ⟨u,v,hu,hv,ho⟩ := orthogonal_pair hd (norm_nonneg x) hr
  let Q := (Submodule.span ℝ {u-x})ᗮ.reflection
  have hx : Q u = x := Submodule.reflection_sub hu
  exact ⟨Q v, (Q.norm_map v).trans hv, by rw [← hx, Q.inner_map_map, ho]⟩

def quad (a : ℝ) (b : Vel d) (c : ℝ) (x : Vel d) := a + ⟪b,x⟫ + c*‖x‖^2

theorem PairInvariant.rectangle (hg : PairInvariant g) (c : Vel d) (ho : inner ℝ x y = 0) :
    g (c+x+y)+g c = g (c+x)+g (c+y) := by
  have hn : ‖x+y‖ = ‖x-y‖ := by
    nlinarith [norm_add_sq_real x y,norm_sub_sq_real x y,norm_nonneg (x+y),norm_nonneg (x-y)]
  let a := (1/2:ℝ) • (x+y)
  let b := (1/2:ℝ) • (x-y)
  have he := hg (c+a) a b (by unfold a b; rw [norm_smul,norm_smul,hn])
  rwa [show c+a+a = c+x+y by unfold a; module,add_sub_cancel_right,
    show c+a+b = c+x by unfold a b; module,
    show c+a-b = c+y by unfold a b; module] at he

theorem PairInvariant.central (hd : 2 ≤ d) (hg : PairInvariant g) (c x : Vel d) :
    g (c+x)+g (c-x)-2*g c = g x+g (-x)-2*g 0 := by
  obtain ⟨y,hy,ho⟩ := normalVector hd c (norm_nonneg x)
  have he := hg 0 x y hy.symm
  have ha := hg.rectangle 0 ho
  have hb := hg.rectangle 0 (show inner ℝ c (-y) = 0 by rw [inner_neg_right,ho,neg_zero])
  simp only [zero_add,zero_sub,← sub_eq_add_neg] at he ha hb
  linarith [hg c x y hy.symm]

variable [NeZero d]

def unitAxis (d : ℕ) [NeZero d] : Vel d := EuclideanSpace.single 0 1

noncomputable def radialEven (g : Vel d → ℝ) (r : ℝ) :=
  g (√r • unitAxis d) + g (-(√r • unitAxis d)) - 2*g 0

theorem PairInvariant.radial (hg : PairInvariant g) (x : Vel d) :
    radialEven g (‖x‖^2) = g x + g (-x) - 2*g 0 := by
  have hh := hg 0 (√(‖x‖^2) • unitAxis d) x (by
    rw [norm_smul,show ‖unitAxis d‖ = 1 by simp [unitAxis],mul_one,sqrt_sq (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)])
  simp only [zero_add,zero_sub] at hh
  exact congrArg (fun a => a-2*g 0) hh
theorem PairInvariant.evenPart (hd : 2 ≤ d) (hg : PairInvariant g) (hc : Continuous g) (x : Vel d) :
    g x + g (-x) - 2*g 0 = radialEven g 1 * ‖x‖^2 := by
  rw [← hg.radial x]
  refine positiveAddLinear (by unfold radialEven; fun_prop) ?_ _ (sq_nonneg _)
  intro a b ha hb
  obtain ⟨u,hu,_⟩ := normalVector hd 0 (sqrt_nonneg a)
  obtain ⟨v,hv,ho⟩ := normalVector hd u (sqrt_nonneg b)
  have he : ‖u‖^2 = a := by rw [hu,sq_sqrt ha]
  have hf : ‖v‖^2 = b := by rw [hv,sq_sqrt hb]
  have hi : ‖u+v‖^2 = a+b := by rw [norm_add_sq_real,he,hf,ho]; ring
  have hp := hg.rectangle 0 ho
  have hq := hg.rectangle 0 (show inner ℝ (-u) (-v) = 0 by simp [ho])
  simp only [zero_add] at hp hq
  rw [← hi,← he,← hf,hg.radial,hg.radial,hg.radial,neg_add]
  linarith

theorem PairInvariant.classify (hd : 2 ≤ d) (hg : PairInvariant g) (hc : Continuous g) :
    ∃ a b c, g = quad a b c := by
  let k := radialEven g 1 / 2
  let f := fun x : Vel d => g x - g 0 - k*‖x‖^2
  have hz : f 0 = 0 := by simp [f]
  have hh (c x : Vel d) : f (c+x) + f (c-x) = 2*f c := by
    unfold f k
    rw [norm_add_sq_real,norm_sub_sq_real]
    linarith only [hg.central hd c x,hg.evenPart hd hc x]
  have hn (x : Vel d) : f (-x) = -f x := by
    have he := hh 0 x
    rw [zero_add,zero_sub,hz] at he
    linarith
  let F : Vel d →+ ℝ := {
    toFun := f
    map_zero' := hz
    map_add' := by
      intro x y
      have he := hh y x
      rw [add_comm y x,← neg_sub x y,hn] at he
      linarith [hh x y] }
  have hF : Continuous F := by change Continuous f; unfold f; fun_prop
  let b := (InnerProductSpace.toDual ℝ (Vel d)).symm (F.toRealLinearMap hF)
  refine ⟨g 0,b,k,?_⟩
  funext x
  have he : inner ℝ b x = f x := InnerProductSpace.toDual_symm_apply
  change g x = g 0 + inner ℝ b x + k*‖x‖^2
  rw [he]
  unfold f
  ring

end P23081.V3
