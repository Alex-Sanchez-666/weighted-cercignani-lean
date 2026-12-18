import DissUpper
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure Flight (p p' : Phase d) (r θ : ℝ) : Prop where
  rad : radius p = r
  pos : 0 < r
  ang : θ ∈ front
  left : ‖p.1 - p'.1‖ ≤ r*θ
  right : ‖p.2 - p'.2‖ ≤ r*θ
  conserved : ‖p.1‖^2 + ‖p.2‖^2 = ‖p'.1‖^2 + ‖p'.2‖^2

lemma Flight.symm_leg {p p' : Phase d} {r θ : ℝ} (h : Flight p p' r θ) :
    Flight p.swap p'.swap r θ := by
  refine ⟨?_,h.pos,h.ang,h.right,h.left,?_⟩
  · simpa [radius,norm_sub_rev p.2 p.1] using h.rad
  simp only [Prod.fst_swap,Prod.snd_swap]
  linarith [h.conserved]

lemma flight_of_state (v : Vel d) (r : Radius) (k σ : Dir d)
    (ha : arc (k,σ) ∈ front) :
    Flight (state v r.val k) (state v r.val σ) r.val (arc (k,σ)) := by
  have hr : 0 < r.val := r.property
  have hs : sin (arc (k,σ)/2) ≤ arc (k,σ) :=
    (sin_le (by linarith [ha.1] : 0 ≤ arc (k,σ)/2)).trans (by linarith [ha.1])
  have hh : ‖(state v r.val k).2 - (state v r.val σ).2‖ ≤ r.val*arc (k,σ) := by
    rw [norm_sub_rev,impact_sin v hr.le k σ]
    exact mul_le_mul_of_nonneg_left hs hr.le
  refine ⟨radius_state _ _ _,hr,ha,?_,hh,?_⟩
  · rw [show (state v r.val k).1 - (state v r.val σ).1 =
        (state v r.val σ).2 - (state v r.val k).2 by unfold state assemble; module,
      norm_sub_rev]
    exact hh
  simp only [state,assemble,norm_add_sq_real,norm_sub_sq_real,norm_smul,unit_dir]
  ring

lemma arc_equal {k σ : Dir d} (h : arc (k,σ) = 0) : k = σ := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [← norm_eq_zero,dir_dist,h]; simp

def CoversLoss (f : Vel d → ℝ) (F U : Phase d → ℝ) (q : Kernel) :=
  ∀ {p p' : Phase d} {r θ : ℝ}, Flight p p' r θ → tensor2 f f p' ≤ tensor2 f f p →
    supporting (tensor2 f f p) (tensor2 f f p') (F p) (F p') ≤ q r θ * U p

end P23081.V3

