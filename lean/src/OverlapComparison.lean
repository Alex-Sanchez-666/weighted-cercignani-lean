import KernelSymmetrize
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def dirDiff (g : R3 → ℝ) (x y : R3) := ENNReal.ofReal ((g y-g x)^2)

noncomputable def dirRow (W : R3 → R3 → ENNReal) (g : R3 → ℝ) (x : R3) :=
  ∫⁻ z, W x z*dirDiff g x z ∂surface

def OverlapLower (W : R3 → R3 → ENNReal) (c : ℝ) : Prop :=
  ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ENNReal.ofReal c ≤ ∫⁻ z, min (W x z) (W y z) ∂surface

variable {W : R3 → R3 → ENNReal} {g : R3 → ℝ} {c : ℝ}

theorem dirDiffTriangle (g : R3 → ℝ) (x y z : R3) :
    dirDiff g x y ≤ 2*(dirDiff g x z + dirDiff g y z) := by
  unfold dirDiff
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    show (2:ENNReal) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2*g z-g x-g y)])

theorem dirFactor (hW : Measurable (Function.uncurry W)) (hg : Measurable g) (x : R3) :
    Measurable (fun z => W x z*dirDiff g x z) :=
  (hW.comp (measurable_const.prodMk measurable_id)).mul
    ((hg.sub measurable_const).pow_const 2).ennreal_ofReal

theorem overlapStep (hW : Measurable (Function.uncurry W)) (hg : Measurable g)
    (ho : OverlapLower W c) (x y : R3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ENNReal.ofReal c * dirDiff g x y ≤ 2*(dirRow W g x + dirRow W g y) := by
  refine (mul_le_mul_of_nonneg_right (ho x y hx hy) (zero_le _)).trans ?_
  rw [← lintegral_mul_const' _ _ (show dirDiff g x y ≠ ⊤ from ENNReal.ofReal_ne_top),dirRow,dirRow,
    ← lintegral_add_left (dirFactor hW hg x),← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro z
  dsimp only
  refine (mul_le_mul_of_nonneg_left (dirDiffTriangle g x y z) (zero_le _)).trans ?_
  rw [mul_left_comm,mul_add (min _ _)]
  gcongr
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem overlapComparison (hW : Measurable (Function.uncurry W)) (hg : Measurable g)
    (ho : OverlapLower W c) :
    ENNReal.ofReal c * (∫⁻ x, ∫⁻ y, dirDiff g x y ∂surface ∂surface) ≤
    (4*surface univ)*(∫⁻ x, dirRow W g x ∂surface) := by
  have hm : Measurable (dirRow W g) := by
    apply Measurable.lintegral_prod_right
    exact hW.mul (((hg.comp measurable_snd).sub (hg.comp measurable_fst)).pow_const 2).ennreal_ofReal
  let A := ∫⁻ x, dirRow W g x ∂surface
  have he (x : R3) (hx : ‖x‖ = 1) : ENNReal.ofReal c * (∫⁻ y, dirDiff g x y ∂surface) ≤
      2*(dirRow W g x*surface univ + A) := by
    unfold A
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const,
      ← lintegral_add_left measurable_const,← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono_ae (surfaceUnit.mono fun y hy => overlapStep hW hg ho x y hx hy)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae (surfaceUnit.mono he)).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (hm.mul_const _),
    lintegral_mul_const _ hm,lintegral_const]
  unfold A
  exact le_of_eq (by ring)
end P23081
