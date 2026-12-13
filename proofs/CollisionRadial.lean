import CollisionRectangle
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

theorem positiveAddLinear {F : ℝ → ℝ} (hc : Continuous F)
    (ha : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F (x+y) = F x + F y) :
    ∀ x : ℝ, 0 ≤ x → F x = F 1*x := by
  have hz : F 0 = 0 := by simpa using (ha 0 0 le_rfl le_rfl).symm
  let G : ℝ →+ ℝ := {
    toFun := fun x => F (max x 0) - F (max (-x) 0)
    map_zero' := by simp
    map_add' := by
      intro x y
      have hh (t : ℝ) : max t 0 - max (-t) 0 = t := by
        rcases le_total t 0 with h|h
        · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
        rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
      have he : max (x+y) 0 + (max (-x) 0 + max (-y) 0) =
          max (-(x+y)) 0 + (max x 0 + max y 0) := by linarith [hh x,hh y,hh (x+y)]
      have hi := congrArg F he
      rw [ha _ _ (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
          ha _ _ (le_max_right _ _) (le_max_right _ _),
          ha _ _ (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
          ha _ _ (le_max_right _ _) (le_max_right _ _)] at hi
      linarith }
  have hG : Continuous G := by change Continuous (fun x : ℝ => F (max x 0) - F (max (-x) 0)); fun_prop
  intro x hx
  have he := map_real_smul G hG x 1
  simp only [smul_eq_mul,mul_one] at he
  simpa [G,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),hz,mul_comm] using he

noncomputable def radialEven (g : R3 → ℝ) (r : ℝ) :=
  g (√r • sphereDir 0 0) + g (-(√r • sphereDir 0 0)) - 2*g 0

theorem PairInvariant.radial (hg : PairInvariant g) (x : R3) :
    radialEven g (‖x‖^2) = g x + g (-x) - 2*g 0 := by
  have hh := hg 0 (√(‖x‖^2) • sphereDir 0 0) x (by
    rw [norm_smul,sphereUnit,mul_one,sqrt_sq (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)])
  simp only [zero_add,zero_sub] at hh
  exact congrArg (fun a => a-2*g 0) hh
end P23081
