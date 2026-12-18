import MassField
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
variable {u v : Vel d → ℝ} {δ r s : ℝ} {M : ℝ≥0∞}

def proximity (δ : ℝ) (u v : Vel d → ℝ) (p : Phase d) :=
  field2 u p.1 * (closedBall p.1 δ).indicator (field2 v) p.2

lemma near_eq (δ : ℝ) (u v : Vel d → ℝ) (p : Phase d) :
    proximity δ u v p = field2 u p.1 *
      ({q : Phase d | radius q ≤ δ}.indicator (fun q => field2 v q.2)) p := by
  simp only [proximity,indicator,mem_closedBall,mem_setOf_eq,radius,dist_eq_norm,norm_sub_rev p.2 p.1]

lemma proximity_meas (hu : SqInt u) (hv : SqInt v) (δ : ℝ) : Measurable (proximity δ u v) := by
  rw [funext (near_eq δ u v)]
  exact ((field2_meas hu.meas).comp measurable_fst).mul
    (((field2_meas hv.meas).comp measurable_snd).indicator
      (measurableSet_le radius_cont.measurable measurable_const))

lemma proximity_int (hu : SqInt u) (hv : SqInt v)
    (hh : ∀ x, (∫⁻ y in closedBall x δ, field2 v y) ≤ M) :
    (∫⁻ p, proximity δ u v p) ≤ sqCost u*M := by
  rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl,
    lintegral_prod _ (proximity_meas hu hv δ).aemeasurable]
  change _ ≤ (∫⁻ x, field2 u x) * M
  rw [← lintegral_mul_const _ (field2_meas hu.meas)]
  apply lintegral_mono; intro x
  simp only [proximity]
  rw [lintegral_const_mul _ ((field2_meas hv.meas).indicator measurableSet_closedBall),
    lintegral_indicator measurableSet_closedBall]
  exact mul_le_mul_of_nonneg_left (hh x) (zero_le _)

end P23081.V3

