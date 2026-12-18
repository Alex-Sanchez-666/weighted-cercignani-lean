import GapRate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem sq_integrable {f : X → ℝ} (hf : Measurable f)
    (h : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≠ ⊤) :
    Integrable (fun x => f x ^ 2) μ :=
  ⟨(hf.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => sq_nonneg _)).mpr (lt_top_iff_ne_top.mpr h)⟩

theorem jensen_diff [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    ENNReal.ofReal (((∫ x, f x ∂μ) - a)^2) ≤ ∫⁻ x, ENNReal.ofReal ((f x - a)^2) ∂μ := by
  by_cases h : (∫⁻ x, ENNReal.ofReal ((f x - a)^2) ∂μ) = ⊤
  · rw [h]; exact le_top
  let g := fun x => f x - a
  let m := ∫ x, g x ∂μ
  have hg : Measurable g := hf.sub measurable_const
  have hi := sq_integrable hg h
  have hi' : Integrable g μ := ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  have he : m = (∫ x, f x ∂μ) - a := by
    have hif : Integrable f μ := by
      convert hi'.add (integrable_const a) using 1
      funext x
      simp only [Pi.add_apply,g,sub_add_cancel]
    simp [m,g,integral_sub hif (integrable_const a)]
  rw [← he,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  suffices (∫ x, 2 * m * g x - m^2 ∂μ) ≤ ∫ x, g x ^ 2 ∂μ by
    rw [integral_sub (hi'.const_mul _) (integrable_const _),integral_const_mul,integral_const] at this
    simp [Measure.real] at this
    unfold m at *
    nlinarith
  exact integral_mono ((hi'.const_mul _).sub (integrable_const _)) hi
    (fun x => by dsimp; nlinarith [sq_nonneg (g x-m)])

def uniformDir (d : ℕ) : Measure (Dir d) := (surf d univ)⁻¹ • surf d

instance uniform_dir_prob [NeZero d] : IsProbabilityMeasure (uniformDir d) := by
  constructor
  rw [uniformDir,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel surf_mass (surf_finite _)]

def dirMean (Z : Dir d → ℝ) := ∫ k, Z k ∂uniformDir d

def dirVar (Z : Dir d → ℝ) :=
  ∫⁻ k, ENNReal.ofReal ((dirMean Z - Z k)^2) ∂surf d

lemma dirVar_le [NeZero d] {Z : Dir d → ℝ} (hZ : Measurable Z) :
    dirVar Z ≤ (surf d univ)⁻¹ * ∫⁻ p, inc Z p ∂surfPair d := by
  rw [lintegral_prod _ (inc_meas hZ).aemeasurable,← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr surf_mass)]
  apply lintegral_mono; intro k
  have h := jensen_diff (μ:=uniformDir d) hZ (Z k)
  rw [uniformDir,lintegral_smul_measure,smul_eq_mul] at h
  exact h

variable {b : ℝ → ℝ}

theorem Angular.variance (h : Angular d b) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ Z : Dir d → ℝ, Measurable Z →
      dirVar Z ≤ C * form (foldB b) Z := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨C,hC,hg⟩ := h.fixed_gap
  refine ⟨(surf d univ)⁻¹ * C,ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr surf_mass) hC,?_⟩
  intro Z hZ
  rw [mul_assoc]
  exact (dirVar_le hZ).trans (mul_le_mul_of_nonneg_left (hg Z hZ) (zero_le _))

end P23081.V3

