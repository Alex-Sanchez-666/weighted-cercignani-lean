import FisherBudget
import ClassicalLandau
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F G : Phase d → ℝ} {a γ : ℝ} {f g h : Density d} {A B : ℝ≥0∞}

lemma root_field_bound (hF : PositiveC1 F) (i j : Fin d) (p : Phase d) :
    ENNReal.ofReal ((classicalField (fun x => √(F x)) i j p)^2) ≤
      ENNReal.ofReal ((classicalField F i j p)^2 / F p) := by
  let w := generator i j p
  have hv := hF.pos p
  have hh := line_value (hF.sqrt.smooth.differentiable le_rfl) p w
  have hu := (line_value (hF.smooth.differentiable le_rfl) p w).sqrt
    (by simpa using hv.ne')
  have he := hh.unique hu
  simp only [zero_smul,add_zero] at he
  apply ENNReal.ofReal_le_ofReal
  unfold classicalField
  rw [he,div_pow,mul_pow,Real.sq_sqrt hv.le]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hv (by linarith)

lemma FisherBound.landau_le (b : FisherBound γ f f A) (hf : PositiveC1 f) :
    landau γ f ≤ (d:ℝ≥0∞)^2 * A := by
  have hF := hf.tensor hf
  have hr : rootPair f = fun p => √(tensor2 f f p) := by
    ext p; simp only [rootPair,tensor2,Real.sqrt_mul (hf.pos _).le]
  have hu : LandRep (rootPair f) (classicalField (fun p => √(tensor2 f f p))) := by
    rw [hr]; exact classical_rep hF.sqrt.smooth
  refine le_trans (show landau γ f ≤ landCost γ (classicalField (fun p => √(tensor2 f f p))) / 2
    from iInf_le_of_le _ (iInf_le _ hu)) ?_
  have hal (z : ℝ≥0∞) : z / 2 ≤ z := by
    exact le_trans le_self_add (ENNReal.add_halves z).le
  refine (hal _).trans ?_
  calc
    _ ≤ ∫⁻ p, ∑ i, ∑ j, fisherTerm γ (tensor2 f f) i j p := by
      apply lintegral_mono; intro p
      unfold fieldCost
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (root_field_bound hF i j p) (zero_le _)
    _ = ∑ i, ∑ j, fisherCost γ (tensor2 f f) i j := by
      rw [lintegral_finset_sum _
        (fun i _ => Finset.measurable_fun_sum _ (fun j _ => fisher_meas γ hF i j))]
      exact Finset.sum_congr rfl fun i _ =>
        lintegral_finset_sum _ (fun j _ => fisher_meas γ hF i j)
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, A :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => b i j
    _ = _ := by simp [sq,mul_assoc]

end P23081.V3

