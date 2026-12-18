import KernelDerivative
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
open scoped ContDiff
variable {e : ℝ} {p : Phase d}

lemma radius_bound (p x : Phase d) : radius p ≤ radius x + 2 * ‖p-x‖ := by
  have h : p.1 - p.2 = (x.1 - x.2) + ((p-x).1 - (p-x).2) := by
    simp only [Prod.fst_sub,Prod.snd_sub]; abel
  unfold radius
  rw [h,two_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans
    (add_le_add (norm_fst_le _) (norm_snd_le _))))

lemma radius_near (hp : 4*e < radius p) {x : Phase d} (hx : x ∈ closedBall p e) :
    0 < radius x ∧ radius p ≤ 2*radius x := by
  rw [mem_closedBall,dist_eq_norm_sub'] at hx
  have h := radius_bound p x
  constructor <;> linarith [norm_nonneg (p-x)]

lemma angular_near (hp : 4*e < radius p) {x : Phase d} (hx : x ∈ closedBall p e)
    {γ Γ : ℝ} (hg : γ ∈ Icc 0 Γ) :
    kinetic γ (radius p) ≤ ENNReal.ofReal (2^Γ) * kinetic γ (radius x) := by
  obtain ⟨hu,hv⟩ := radius_near hp hx
  rw [kinetic,kinetic,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (norm_nonneg _) hv hg.1).trans ?_
  rw [Real.mul_rpow (by norm_num) hu.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hg.2)
    (by positivity)

lemma kernel_identity (he : 0 < e) {F : Phase d → ℝ} {H : LandField d}
    (hf : LocallyIntegrable F) (h : LandRep F H) (hp : 4*e < radius p) (i j : Fin d) :
    classicalField (regularize he F) i j p = regularize he (H i j) p := by
  have hk : HasCompactSupport (fun x => phaseKernel he (p-x)) :=
    (isCompact_closedBall p e).of_isClosed_subset (isClosed_tsupport _) (kernel_support he p)
  have ha : tsupport (fun x => phaseKernel he (p-x)) ⊆ away d :=
    fun _ hx => (radius_near hp (kernel_support he p hx)).1
  have hh := h.weak i j _ (kernel_test he p) hk ha
  simp_rw [kernel_field,mul_neg] at hh
  rw [integral_neg,neg_inj] at hh
  rw [classicalField,regular_gradient he hf]
  exact hh

end P23081.V3

