import HeatLoss
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
structure HeatAngular (d : ℕ) (b : ℝ → ℝ) (ν : ℝ) : Prop extends Angular d b where
  index : 0 ≤ ν
  high : ν < 2
  rate : Below (H (beta d b)) (power ν)

variable {ν : ℝ} {b : ℝ → ℝ}

lemma PowerAngular.heat (h : PowerAngular d b ν) (hν : 0 < ν) : HeatAngular d b ν := by
  have hi := h.measured hν count_shape
  rw [count_value] at hi
  exact ⟨h.toAngular,hν.le,h.range.2,hi.1⟩

lemma Angular.heat (h : Angular d b) [IsFiniteMeasure (beta d b)] :
    HeatAngular d b 0 :=
  ⟨h,le_rfl,by norm_num,(finite_count h.second h.nonzero).1⟩

lemma PowerAngular.heat_log (h : PowerAngular d b 0) (hn : 0 < ν) (hu : ν < 2) :
    HeatAngular d b ν :=
  ⟨h.toAngular,hn.le,hu,by simpa using h.count_law.count.2 ν hn⟩

lemma HeatAngular.uniform_count (h : HeatAngular d b ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → H (beta d b) s ≤ C*s^ν := by
  obtain ⟨D,hD,hk⟩ := h.rate
  obtain ⟨T,hT⟩ := eventually_atTop.mp hk
  let M := ∫ θ, θ^2 ∂beta d b
  have hm : 0 < M := h.nonzero
  have ht : 0 < max 1 T := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max D (2*M*(max 1 T)^(2-ν)),lt_max_of_lt_left hD,?_⟩
  intro s hs
  rcases le_total T s with ha|ha
  · exact (show H (beta d b) s ≤ D*s^ν from hT _ ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hh := angular_bounds h.second s
  have he : s^2 = s^(2-ν)*s^ν := by rw [← Real.rpow_add hs,sub_add_cancel,Real.rpow_two]
  have hi : H (beta d b) s ≤ 2*M*s^2 := by unfold M; linarith [hh.1,hh.2]
  rw [he] at hi
  apply hi.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hs.le (ha.trans (le_max_right _ _)) (sub_nonneg.mpr h.high.le))
    (by positivity)) (by positivity)
end P23081.V3

