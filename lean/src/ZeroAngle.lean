import TraceL1
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}

theorem surfaceReverse : MeasurePreserving (fun n : R3 => -n) surface surface := by
  refine ⟨measurable_neg,?_⟩
  ext S hS
  have hh := surfaceNeg (H := S.indicator (fun _ => (1 : ENNReal)))
    (measurable_const.indicator hS)
  rw [Measure.map_apply measurable_neg hS]
  change (∫⁻ x, ((fun n : R3 => -n) ⁻¹' S).indicator (fun _ => (1 : ENNReal)) x ∂surface) = _ at hh
  simpa only [lintegral_indicator (measurable_neg hS),lintegral_indicator hS,
    setLIntegral_one] using hh

theorem surfaceLinearZero (u : R3) : (∫ n, inner ℝ u n ∂surface) = 0 := by
  have hm : Measurable (fun n => inner ℝ u n) := branchDotMeas measurable_const measurable_id
  have hh := integral_map (μ := surface) measurable_neg.aemeasurable
    (f := fun n => inner ℝ u n) hm.aestronglyMeasurable
  rw [surfaceReverse.map_eq] at hh
  simp only [inner_neg_right,integral_neg] at hh
  linarith

theorem surfaceLinearInt (u : R3) : Integrable (fun n => inner ℝ u n) surface := by
  have hm : Measurable (fun n => inner ℝ u n) := branchDotMeas measurable_const measurable_id
  apply (integrable_const ‖u‖).mono' hm.aestronglyMeasurable
  filter_upwards [surfaceUnit] with n hn
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm u n).trans_eq (by rw [hn,mul_one])

theorem branchZeroPoint (g : R3 → ℝ) (v w n : R3) :
    inner ℝ (v-w) n * (g (v-backwardKick v w n)*g (w+backwardKick v w n)) =
      impactTerm g v w n + inner ℝ (v-w) n * (g v*g w) := by
  unfold backwardKick impactTerm
  split
  next h => rw [max_eq_left h.le]; ring
  next h => simp [max_eq_right (not_lt.mp h)]
end P23081
