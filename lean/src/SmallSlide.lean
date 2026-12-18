import ZeroDissipation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {u : Vel d → ℝ}

lemma small_slide (hu : SqInt u) (hc : Continuous u) {x : ℕ → Vel d}
    (hx : Tendsto x atTop (𝓝 0)) : Strong2 (fun n => slide (x n) u) u := by
  unfold Strong2
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra h
  have hh : ∃ᶠ n in atTop, ε ≤ dist (mass2 (slide (x n) u-u)) 0 := by
    simpa only [not_eventually,not_lt] using h
  obtain ⟨g,hg,hg'⟩ := exists_seq_forall_of_frequently hh
  let U := fun n => slide (x (g n)) u + u
  have hi (n) : SqInt (U n) := (hu.slide _).add hu
  have hb (n) : mass2 (U n) ≤ 4 * mass2 u - ε := by
    have he' := hg' n
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mass2_nn _)] at he'
    rw [mass2_sub (hu.slide _) hu,mass2_slide] at he'
    unfold U
    rw [mass2_add (hu.slide _) hu,mass2_slide]
    linarith
  have ht : ∀ᵐ y, Tendsto (fun n => U n y) atTop (𝓝 ((u+u) y)) := by
    apply Eventually.of_forall
    intro y
    have hy := (tendsto_const_nhds (x:=y)).add (hx.comp hg)
    rw [add_zero] at hy
    exact ((hc.tendsto y).comp hy).add tendsto_const_nhds
  have hsq := sqCost_limit (fun n => (hi n).meas) ht (C:=ENNReal.ofReal (4 * mass2 u - ε))
    (Eventually.of_forall fun n => by rw [(hi n).cost]; exact ENNReal.ofReal_le_ofReal (hb n))
  rw [(hu.add hu).cost,mass2_add hu hu,pair2_self] at hsq
  have := (ENNReal.ofReal_le_ofReal_iff ((mass2_nn _).trans (hb 0))).mp hsq
  linarith

end P23081.V3

