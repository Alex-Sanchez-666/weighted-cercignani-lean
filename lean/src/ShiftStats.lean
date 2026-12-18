import TestMoments
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def displaced (g : Vel d → ℝ) (u : Vel d) (x : Vel d) := g (x-u)

variable {g : Vel d → ℝ} {e : ℝ}

lemma Stats.shifted (h : Stats g 1 e) (he : ∀ x, g (-x) = g x) (u : Vel d) :
    Stats (displaced g u) 1 (e+‖u‖^2) := by
  have hi : Integrable (fun x => ⟪u,x⟫ * g x) := h.finite.inner u
  have ho : (∫ x, ⟪u,x⟫ * g x) = 0 := by
    have ht := integral_neg_eq_self (fun x => ⟪u,x⟫ * g x) volume
    simp only [he,inner_neg_right,neg_mul,integral_neg] at ht
    linarith
  let F := fun x => ‖x‖^2 * g x + 2 * (⟪u,x⟫ * g x) + ‖u‖^2 * g x
  have hj := hi.const_mul 2
  have hk := h.int.const_mul (‖u‖^2)
  have hv : Integrable F := (h.eint.add hj).add hk
  have hu : (fun x => ‖x‖^2 * displaced g u x) = fun x => F (x-u) := by
    funext x; dsimp only [F,displaced]
    have ht := norm_add_sq_real u (x-u)
    rw [show u+(x-u) = x by abel] at ht
    rw [ht]; ring
  refine ⟨h.meas.comp (by fun_prop : Measurable (fun x => x-u)),fun _ => h.pos _,
    h.int.comp_sub_right u,(integral_sub_right_eq_self g u).trans h.mass,?_,?_⟩
  · rw [hu]; exact hv.comp_sub_right u
  · rw [hu,integral_sub_right_eq_self F u]
    unfold F
    have hr : Integrable (fun x => ‖x‖^2 * g x + 2 * (⟪u,x⟫ * g x)) := h.eint.add hj
    rw [integral_add hr hk,integral_add h.eint hj,h.energy,integral_const_mul,
      integral_const_mul,h.mass,ho]
    ring

end P23081.V3

