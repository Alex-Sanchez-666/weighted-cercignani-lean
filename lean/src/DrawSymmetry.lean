import DrawMap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def rearrange (s n : ℕ) (σ : Equiv.Perm (Fin s)) :
    (Fin s ↪ Fin n) ≃ (Fin s ↪ Fin n) where
  toFun e := σ.toEmbedding.trans e
  invFun e := σ.symm.toEmbedding.trans e
  left_inv e := by ext k; simp
  right_inv e := by ext k; simp

lemma label_event (z : Cloud) (i j : Fin s) {E : Set GasState} (hE : MeasurableSet E) :
    draw s z ((eval i) ⁻¹' E) = draw s z ((eval j) ⁻¹' E) := by
  classical
  rw [drawApply ((measurable_pi_apply i) hE),drawApply ((measurable_pi_apply j) hE)]
  congr 1
  apply Fintype.sum_equiv (rearrange s z.1 (Equiv.swap j i))
  intro e
  have he : picked (rearrange s z.1 (Equiv.swap j i) e) z.2 j = picked e z.2 i := by
    simp [picked,rearrange]
  change (if picked e z.2 i ∈ E then (1:ℝ≥0∞) else 0) =
    (if picked (rearrange s z.1 (Equiv.swap j i) e) z.2 j ∈ E then (1:ℝ≥0∞) else 0)
  rw [he]

lemma same_label (P : Measure Cloud) (i j : Fin s) :
    (ordinaryLaw P s).map (eval i) = (ordinaryLaw P s).map (eval j) := by
  ext E hE
  rw [Measure.map_apply (measurable_pi_apply i) hE,Measure.map_apply (measurable_pi_apply j) hE,
    ordinaryLaw,drawNormalized,drawMeasure,Measure.smul_apply,Measure.smul_apply,
    Measure.bind_apply ((measurable_pi_apply i) hE) (drawMeas s).aemeasurable,
    Measure.bind_apply ((measurable_pi_apply j) hE) (drawMeas s).aemeasurable]
  simp_rw [label_event _ i j hE]

end P23081.V3

