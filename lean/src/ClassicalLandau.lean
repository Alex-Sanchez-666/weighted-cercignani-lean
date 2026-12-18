import LandauTest
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped ContDiff
variable {F φ : Phase d → ℝ}

lemma field_adjoint (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (i j : Fin d) :
    (∫ p, F p * classicalField φ i j p) = -(∫ p, classicalField F i j p * φ p) := by
  by_cases h : i = j
  · subst j; simp [classicalField,generator]
  have hm (i j : Fin d) := derivative_test hφ hc (relCoord j)
    (((component_C1 i).mul hF).continuous)
  have hn (i j : Fin d) :
      Integrable (fun p => (relComponent i p * fderiv ℝ F p (relCoord j)) * φ p) :=
    (((component_C1 i).continuous.mul
      ((hF.continuous_fderiv le_rfl).clm_apply continuous_const)).mul hφ.continuous)
      |>.integrable_of_hasCompactSupport hc.mul_left
  have he (G : Phase d → ℝ) (p : Phase d) :
      classicalField G i j p = relComponent i p * fderiv ℝ G p (relCoord j) -
      relComponent j p * fderiv ℝ G p (relCoord i) := by
    simp only [classicalField,generator,map_sub,map_smul,smul_eq_mul,relComponent]
  simp only [he,mul_sub,sub_mul,mul_left_comm (F _) (relComponent _ _),
    ← mul_assoc (relComponent _ _) (F _)]
  rw [integral_sub (hm i j) (hm j i),integral_sub (hn i j) (hn j i),
    adjoint_coord h hF hφ hc,adjoint_coord (Ne.symm h) hF hφ hc]
  ring

theorem classical_rep (hF : ContDiff ℝ 1 F) : LandRep F (classicalField F) := by
  refine ⟨fun i j => (classical_cont hF i j).measurable,
    fun i j => (classical_cont hF i j).locallyIntegrable.locallyIntegrableOn _,
    ?_,?_,fun i j φ hφ hc _ => field_adjoint hF (hφ.of_le (by simp)) hc i j⟩
  · intro i j p hp
    have h : p.1-p.2 = 0 := norm_eq_zero.mp hp
    rw [classicalField,generator,h]; simp
  intro i j p
  rw [classicalField,classicalField,generator,generator,← map_neg,neg_sub]

end P23081.V3

