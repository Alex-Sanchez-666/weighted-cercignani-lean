import DirectionIntegral
import Bracket
open MeasureTheory Real Set Filter
open scoped NNReal ContDiff
namespace P23081
noncomputable def isotropicKernel (K : Kernel) : Kernel :=
  {hardSection with γ := K.γ, soft := K.soft}

theorem isotropicRate (K : Kernel) (x y : R3) : scatterRate (isotropicKernel K) x y ≤ 1 := by
  norm_num [scatterRate,isotropicKernel,hardSection,symAngular,ENNReal.ofReal_le_one]

variable {K : Kernel} {b : ℝ} {g : R3 → ℝ}
theorem isotropicDirections (ho : OverlapLower (scatterRate K) b)
    (hg : Measurable g) (c : R3) (r : ℝ) :
    ENNReal.ofReal b*directionCost (isotropicKernel K) g c r ≤
      (4*surface univ)*directionCost K g c r := by
  refine le_trans ?_ (overlapComparison (scatterRateMeas K) (sumProfileMeas hg c r) ho)
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  exact mul_le_of_le_one_left (zero_le _) (isotropicRate K x y)

theorem isotropicFormENN (ho : OverlapLower (scatterRate K) b) {C : ℝ≥0}
    (hl : LipschitzWith C g) :
    ENNReal.ofReal b * ENNReal.ofReal (sphereQ (isotropicKernel K) g) ≤
      (4*surface univ)*ENNReal.ofReal (sphereQ K g) := by
  have hn : 4*surface univ ≠ ⊤ := by finiteness
  rw [formDirections _ hl,formDirections _ hl,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ hn]
  apply lintegral_mono
  intro c
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ hn]
  apply lintegral_mono
  intro r
  dsimp only
  rw [mul_left_comm (ENNReal.ofReal b),mul_left_comm (4*surface univ),
    mul_left_comm (ENNReal.ofReal b) (ENNReal.ofReal (thermalFactor _ _ _)),
    mul_left_comm (4*surface univ) (ENNReal.ofReal (thermalFactor _ _ _))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (isotropicDirections ho hl.continuous.measurable c r) (zero_le _)) (zero_le _)

theorem formNonneg (K : Kernel) (g : R3 → ℝ) : 0 ≤ quadraticForm K g :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _) (by norm_num)

theorem isotropicForm (hb : 0 < b) (ho : OverlapLower (scatterRate K) b) {C : ℝ≥0}
    (hl : LipschitzWith C g) :
    b * quadraticForm (isotropicKernel K) g ≤ 4 * surface.real univ * quadraticForm K g := by
  have h := isotropicFormENN ho hl
  rw [sphereQEq _ hl.continuous.measurable,sphereQEq _ hl.continuous.measurable] at h
  have hh := ENNReal.toReal_mono (by finiteness) h
  simpa [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (formNonneg _ _)] using hh

theorem spectralOfIsotropic {k : ℝ} (hb : 0 < b) (ho : OverlapLower (scatterRate K) b)
    (hs : Spectral (isotropicKernel K) k) : Spectral K k := by
  obtain ⟨c,hc,hg⟩ := hs
  have hu := measureReal_nonneg (μ := surface) (s := univ)
  refine ⟨b*c/(1+4*surface.real univ),by positivity,?_⟩
  intro g hm ht
  obtain ⟨a,ha⟩ := hg g hm ht
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ht hm (by simp)
  refine ⟨a,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left ha hb.le).trans
    ((isotropicForm hb ho hC).trans (by nlinarith [formNonneg K g]))
end P23081
