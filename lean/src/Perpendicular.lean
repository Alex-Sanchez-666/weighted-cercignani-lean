import ShiftCorrelation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem orthogonal_pair (hd : 2 ≤ d) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ u v : Vel d, ‖u‖ = r ∧ ‖v‖ = s ∧ ⟪u,v⟫ = 0 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨EuclideanSpace.single i r,EuclideanSpace.single j s,?_,?_,?_⟩
  · simp [Real.norm_eq_abs,abs_of_nonneg hr]
  · simp [Real.norm_eq_abs,abs_of_nonneg hs]
  · simp [EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,hij]

lemma orthogonal_norm {u v : Vel d} (h : ⟪u,v⟫ = 0) :
    ‖u+v‖ = √(‖u‖^2+‖v‖^2) := by
  rw [← sqrt_sq (norm_nonneg (u+v)),norm_add_sq_real,h]
  simp

lemma orthogonal_split (hd : 2 ≤ d) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    ∃ u v : Vel d, ‖u‖ = r ∧ ‖u+v‖ = s ∧ ⟪u,v⟫ = 0 := by
  obtain ⟨u,v,hu,hv,ho⟩ := orthogonal_pair hd hr (sqrt_nonneg (s^2-r^2))
  refine ⟨u,v,hu,?_,ho⟩
  rw [orthogonal_norm ho,hu,hv,sq_sqrt (by nlinarith),show r^2+(s^2-r^2)=s^2 by ring, sqrt_sq (hr.trans hs)]

end P23081.V3

