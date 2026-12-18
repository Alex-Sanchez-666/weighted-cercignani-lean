import UniformGrazing
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped ContDiff
variable {F φ : Phase d → ℝ}

def relComponent (i : Fin d) (p : Phase d) := (p.1-p.2) i

lemma component_C1 (i : Fin d) : ContDiff ℝ 1 (relComponent i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp (contDiff_fst.sub contDiff_snd)

lemma component_line {i j : Fin d} (h : i ≠ j) (p : Phase d) :
    HasDerivAt (fun t : ℝ => relComponent i (p + t • relCoord j)) 0 0 := by
  have hh (t : ℝ) : relComponent i (p + t • relCoord j) = relComponent i p := by
    simp [relComponent,relCoord,unitCoord,EuclideanSpace.single_apply,h]
  simp_rw [hh]
  exact hasDerivAt_const _ _

lemma component_product {i j : Fin d} (h : i ≠ j) (hF : ContDiff ℝ 1 F) (p : Phase d) :
    fderiv ℝ (fun x => relComponent i x * F x) p (relCoord j) =
      relComponent i p * fderiv ℝ F p (relCoord j) := by
  have hi := (component_line h p).mul (line_value (hF.differentiable le_rfl) p (relCoord j))
  have hu := line_value (((component_C1 i).mul hF).differentiable le_rfl) p (relCoord j)
  simpa using hu.unique hi

lemma derivative_test (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (p : Phase d) (hf : Continuous F) :
    Integrable (fun x => F x * fderiv ℝ φ x p) := by
  have h : Continuous (fun x => fderiv ℝ φ x p) :=
    (hφ.continuous_fderiv le_rfl).clm_apply continuous_const
  have hi : HasCompactSupport (fun x => fderiv ℝ φ x p) :=
    (hc.fderiv ℝ).mono (by
      intro x hx hh
      apply hx
      exact congrArg (fun A : Phase d →L[ℝ] ℝ => A p) hh)
  exact (hf.mul h).integrable_of_hasCompactSupport hi.mul_left

lemma adjoint_coord {i j : Fin d} (h : i ≠ j)
    (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ p, (relComponent i p * F p) * fderiv ℝ φ p (relCoord j)) =
      -∫ p, (relComponent i p * fderiv ℝ F p (relCoord j)) * φ p := by
  have hg := (component_C1 i).mul hF
  have hj := (hg.continuous_fderiv le_rfl).clm_apply (continuous_const (y:=relCoord j))
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hj.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (derivative_test hφ hc _ hg.continuous)
    ((hg.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (hg.differentiable le_rfl) (hφ.differentiable le_rfl)
  simpa only [component_product h hF] using hi

end P23081.V3

