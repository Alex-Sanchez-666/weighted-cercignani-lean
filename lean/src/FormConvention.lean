import WholeComparison
import LinearProjection
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def eventSquare (g : R3 → ℝ) (v w σ : R3) :=
  quadDensity g ((v,w),out v w σ,out v w (-σ))

lemma square_meas {g : R3 → ℝ} (hg : Measurable g) (v w : R3) :
    Measurable (eventSquare g v w) := by
  unfold eventSquare quadDensity
  dsimp only
  unfold out
  fun_prop

lemma square_even (g : R3 → ℝ) (v w σ : R3) :
    eventSquare g v w (-σ) = eventSquare g v w σ := by
  simp only [eventSquare,quadDensity,neg_neg,add_comm (g (out v w (-σ)))]

lemma quadratic_point (K : P23081.Kernel) (g : R3 → ℝ) (v w σ : R3)
    (ha : angle (v-w) σ ∈ Ioo 0 π) :
    let U := sphereKernel K (formPair K g) ((v,w),σ)
    0 ≤ U ∧ ENNReal.ofReal U = (4:ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal (‖v-w‖^K.γ * K.b (angle (v-w) σ)) * eventSquare g v w σ) := by
  have hb := K.pos _ ⟨ha.1,ha.2.le⟩
  let X := equil (v,w) * (g (out v w σ)+g (out v w (-σ))-(g v + g w))^2
  have hx : 0 ≤ X := mul_nonneg (equil_pos _).le (sq_nonneg _)
  have he : sphereKernel K (formPair K g) ((v,w),σ) =
      (4:ℝ)⁻¹ * ((‖v-w‖^K.γ * K.b (angle (v-w) σ)) * X) := by
    simp only [sphereKernel,formPair,after_plus_eq,after_minus_eq,X,equil,angle,
      deflection,maxwell_three]
    ring
  dsimp only
  rw [he,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_mul (by positivity : 0 ≤ ‖v-w‖^K.γ * K.b (angle (v-w) σ))]
  exact ⟨by positivity,by norm_num [X,eventSquare,quadDensity]⟩

theorem sphereQ_agrees (K : P23081.Kernel) {g : R3 → ℝ} {C : NNReal} (hg : LipschitzWith C g) :
    ENNReal.ofReal (sphereQ K g) = linearForm (product K.γ (foldDensity K.b)) g :=
  sphere_factor K (sphereKernelMeas K (formPairMeas K hg.continuous.measurable)) (sphereQInt K hg)
    (eventSquare g) (square_meas hg.continuous.measurable) (square_even g) (quadratic_point K g)

end P23081.V3

