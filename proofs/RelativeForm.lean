import OverlapComparison
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def scatterRate (K : Kernel) (x y : R3) :=
  ENNReal.ofReal (symAngular K (arccos (inner ℝ x y)))
noncomputable def sumProfile (g : R3 → ℝ) (c : R3) (r : ℝ) (x : R3) :=
  g (splitPair c (r • x)).1 + g (splitPair c (r • x)).2
noncomputable def thermalFactor (γ : ℝ) (c : R3) (r : ℝ) :=
  M c*M c*exp (-(r^2/4))*r^γ/4

theorem scatterRateMeas (K : Kernel) : Measurable (Function.uncurry (scatterRate K)) :=
  ((symmetricKernel K).meas.comp (measurable_arccos.comp (by fun_prop))).ennreal_ofReal

theorem sumProfileMeas {g : R3 → ℝ} (hg : Measurable g) (c : R3) (r : ℝ) :
    Measurable (sumProfile g c r) := by unfold sumProfile splitPair; fun_prop

theorem splitGaussian (c u : R3) :
    M (splitPair c u).1 * M (splitPair c u).2 = M c*M c*exp (-(‖u‖^2/4)) := by
  simp only [splitPair,M,gaussian]
  rw [mul_mul_mul_comm,← exp_add,mul_mul_mul_comm (√(2/π)/(4*π)) (exp (-(‖c‖^2/2))),
    ← exp_add,mul_assoc _ (exp _) (exp _),← exp_add]
  congr 2
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem afterSplit (c u v : R3) :
    afterPlus (splitPair c u,v) = (splitPair c v).1 ∧
    afterMinus (splitPair c u,v) = (splitPair c v).2 := by
  simp only [afterPlus,afterMinus,splitPair]
  constructor <;> module

noncomputable def fullRate (K : Kernel) (g : R3 → ℝ) (z : SpherePhase) :=
  sphereKernel (symmetricKernel K) (formPair (symmetricKernel K) g) z

theorem fullRateSplit (K : Kernel) (g : R3 → ℝ) (c : R3) {r : ℝ} (hr : 0 < r)
    {x : R3} (hx : ‖x‖ = 1) (y : R3) :
    ENNReal.ofReal (fullRate K g (splitPair c (r • x),y)) =
      ENNReal.ofReal (thermalFactor K.γ c r) *
        (scatterRate K x y * dirDiff (sumProfile g c r) x y) := by
  have he : ‖r • x‖ = r := by rw [norm_smul,hx,mul_one,Real.norm_of_nonneg hr.le]
  have ha : deflection (r • x) y = arccos (inner ℝ x y) := by
    rw [deflection,he,real_inner_smul_left,mul_div_cancel_left₀ _ hr.ne']
  have ht : 0 ≤ thermalFactor K.γ c r := by
    have := Mpos c; unfold thermalFactor; positivity
  have hb : 0 ≤ symAngular K (arccos (inner ℝ x y)) := le_max_right _ _
  simp only [fullRate,sphereKernel,formPair,splitDiff,he,ha,splitGaussian,
    (afterSplit _ _ _).1,(afterSplit _ _ _).2,symmetricKernel,scatterRate,dirDiff,sumProfile]
  rw [← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul ht]
  congr 1
  unfold thermalFactor
  ring
end P23081
