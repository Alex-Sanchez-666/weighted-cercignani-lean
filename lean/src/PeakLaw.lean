import PeakValues
import PolarStrip
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def peakI (r : ℝ) := {θ : ℝ | 1 ≤ r ∧ 1/2 < r*θ ∧ r*θ < 1}
def peakAdd (d : ℕ) (r : ℝ) := r^3 * peakEnv d r
def peakB (d : ℕ) : Kernel := fun r θ =>
  1 + strip d (peakI r) (fun _ => peakAdd d r) θ

variable {θ r : ℝ}

lemma peakI_meas (r : ℝ) : MeasurableSet (peakI r) := by
  unfold peakI
  exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const
    (measurable_const.mul measurable_id)).inter
      (measurableSet_lt (measurable_const.mul measurable_id) measurable_const))

lemma peakI_eq (hr : 1 ≤ r) : peakI r = Ioo ((1/2)/r) (1/r) := by
  have hp := zero_lt_one.trans_le hr
  ext x
  simp only [peakI,mem_setOf_eq,hr,true_and,mem_Ioo,div_lt_iff₀ hp,lt_div_iff₀ hp,mul_comm x]

lemma peak_inside (r : ℝ) : peakI r ⊆ front := by
  intro θ h
  have ha := h.1
  rw [peakI_eq ha] at h
  have hp := zero_lt_one.trans_le ha
  exact ⟨lt_trans (by positivity) h.1,
    h.2.le.trans (((div_le_one hp).mpr ha).trans front_interval)⟩

lemma peakB_meas (d : ℕ) : Measurable (uncurry (peakB d)) := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ peakI z.1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)).inter
        (measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const))
  have h : Measurable (fun z : ℝ × ℝ => peakAdd d z.1) := (measurable_fst.pow_const 3).mul ((peak_meas d).comp measurable_fst)
  exact (measurable_const (a:=(1:ℝ))).add ((h.div (measurable_snd.sin.pow_const (d-2))).indicator hs)

lemma peakB_base (d : ℕ) (hr : 0 < r) (ht : θ ∈ front) : 1 ≤ peakB d r θ := by
  have hp := (peak_bounds d hr).1
  exact le_add_of_nonneg_right (strip_nonneg d (I:=peakI r) (g:=fun _ => peakAdd d r)
    (fun _ _ => by unfold peakAdd; positivity) _ ht)

lemma peak_polar (d : ℕ) (r θ : ℝ) :
    polarWeight d (peakB d r) θ = sin θ^(d-2) +
      (peakI r).indicator (fun _ => peakAdd d r) θ := by
  rw [← strip_polar d (peak_inside r),polarWeight,polarWeight,peakB,add_mul,one_mul]
end P23081.V3

