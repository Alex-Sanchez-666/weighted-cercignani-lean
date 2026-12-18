import RadialSplit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def axis (d : ℕ) : Dir (d+1) := ⟨EuclideanSpace.single 0 (1:ℝ), by simp⟩
def axes (x : Vel (d+1)) : ℝ × Vel d :=
  (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ))

theorem axes_preserves : MeasurePreserving (axes (d:=d)) := by
  let H := ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin d))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (d+1))))
  exact H

theorem axes_sq (x : Vel (d+1)) :
    ‖x‖ = √((axes x).1^2 + ‖(axes x).2‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg x),EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
    EuclideanSpace.norm_sq_eq]
  simp [axes,Real.norm_eq_abs]

theorem axes_dot (x : Vel (d+1)) : inner ℝ (axis d).val x = (axes x).1 := by
  simp [axis,axes,EuclideanSpace.inner_single_left]

theorem choose_turn (k u : Dir d) : ∃ Q : Iso d, Q k.val = u.val :=
  ⟨_,Submodule.reflection_sub (by simp : ‖k.val‖ = ‖u.val‖)⟩

theorem arc_turn (Q : Iso d) (k u : Dir d) :
    arc (turn Q k,turn Q u) = arc (k,u) := by
  simp [arc,chord,Q.inner_map_map]

theorem arc_congr (k u : Dir d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f (arc (k,σ)) ∂surf d) = ∫⁻ σ, f (arc (u,σ)) ∂surf d := by
  obtain ⟨Q,hQ⟩ := choose_turn k u
  have ht : turn Q k = u := Subtype.ext hQ
  rw [← ht, ← (turn_preserves Q).lintegral_comp
    (f:=fun σ => f (arc (turn Q k,σ))) (by fun_prop)]
  simp_rw [arc_turn]

end P23081.V3

