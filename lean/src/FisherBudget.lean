import FisherTerm
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F G : Phase d → ℝ} {a γ : ℝ} {f g h : Density d} {A B : ℝ≥0∞}

lemma fisher_add (hF : PositiveC1 F) (hG : PositiveC1 G) (γ : ℝ) (i j : Fin d) :
    fisherCost γ (F+G) i j ≤ fisherCost γ F i j + fisherCost γ G i j := by
  unfold fisherCost
  rw [← lintegral_add_left (fisher_meas _ hF _ _)]
  apply lintegral_mono; intro p
  dsimp only
  have h := (hF.smooth.differentiable le_rfl p).hasFDerivAt.add
    (hG.smooth.differentiable le_rfl p).hasFDerivAt
  rw [fisherTerm,fisherTerm,fisherTerm,← mul_add,Pi.add_apply]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  have he : classicalField (F+G) i j p = classicalField F i j p + classicalField G i j p :=
    congrArg (fun D : Phase d →L[ℝ] ℝ => D (generator i j p)) h.fderiv
  rw [he]
  exact (ENNReal.ofReal_le_ofReal (fisher_combine (hF.pos p) (hG.pos p) _ _)).trans
    ENNReal.ofReal_add_le

lemma fisher_scale (hF : PositiveC1 F) (ha : 0 < a) (γ : ℝ) (i j : Fin d) :
    fisherCost γ (a • F) i j = ENNReal.ofReal a * fisherCost γ F i j := by
  unfold fisherCost
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro p
  dsimp only
  have h := (hF.smooth.differentiable le_rfl p).hasFDerivAt.const_smul a
  have he : classicalField (a • F) i j p = a * classicalField F i j p :=
    congrArg (fun D : Phase d →L[ℝ] ℝ => D (generator i j p)) h.fderiv
  rw [fisherTerm,fisherTerm,he,Pi.smul_apply,smul_eq_mul,mul_left_comm (ENNReal.ofReal a),
    ← ENNReal.ofReal_mul ha.le]
  have hp := hF.pos p
  congr 2
  field_simp

def FisherBound (γ : ℝ) (f g : Density d) (A : ℝ≥0∞) :=
  ∀ i j, fisherCost γ (tensor2 f g) i j ≤ A

end P23081.V3

