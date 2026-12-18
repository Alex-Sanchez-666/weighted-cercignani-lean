import ImpactGeometry
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def FastSlow (R D : ℝ) (p : Phase d) : Prop := R < ‖p.1‖ ∧ ‖p.2‖ ≤ D
def farPairs (R D : ℝ) : Set (Phase d) := {p | FastSlow R D p}

theorem farPairs_meas (R D : ℝ) : MeasurableSet (farPairs R D (d:=d)) :=
  (measurableSet_lt measurable_const measurable_fst.norm).inter
    (measurableSet_le measurable_snd.norm measurable_const)

variable {R D L : ℝ}

theorem far_radius (hD : 8*D ≤ R) (hL : 8*L ≤ R) {p : Phase d} (hp : FastSlow R D p) :
    4*L ≤ radius p ∧ 4*D ≤ radius p ∧ ‖p.1‖/2 ≤ radius p ∧ radius p ≤ 2*‖p.1‖ := by
  unfold radius
  obtain ⟨h₁,h₂⟩ := hp
  have h := (le_abs_self _).trans (abs_norm_sub_norm_le p.1 p.2)
  have k := norm_sub_le p.1 p.2
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem far_state (hD : 8*D ≤ R) (hL : 8*L ≤ R) {v : Vel d} (r : Radius) {k : Dir d}
    (hp : FastSlow R D (state v r.val k)) :
    4*L ≤ r.val ∧ 4*D ≤ r.val ∧ ‖(state v r.val k).1‖/2 ≤ r.val ∧
    r.val ≤ 2*‖(state v r.val k).1‖ := by simpa only [radius_state] using far_radius hD hL hp

theorem fast_bounds (hD : 8*D ≤ R) (hL : 8*L ≤ R) (hLD : 2*π*D ≤ L)
    {v : Vel d} (r : Radius) {k σ : Dir d} (hp : FastSlow R D (state v r.val k))
    (ht : arc (k,σ) ∈ Icc (L/r.val) (π/2)) :
    r.val/4 ≤ ‖(state v r.val σ).1‖ ∧ ‖(state v r.val σ).1‖ ≤ 2*r.val ∧
      r.val * arc (k,σ) / (2*π) ≤ ‖(state v r.val σ).2‖ ∧
      L / (2*π) ≤ ‖(state v r.val σ).2‖ ∧ ‖(state v r.val σ).2‖ ≤ 2*r.val := by
  have hr : 0 < r.val := r.property
  have hd := (far_state hD hL r hp).2.1
  set p := state v r.val k
  set q := state v r.val σ
  have hw : ‖p.2‖ ≤ D := hp.2
  have hi : ‖q.1 - p.2‖ = r.val * cos (arc (k,σ)/2) := impact_cos v hr.le k σ
  have hj : ‖q.2 - p.2‖ = r.val * sin (arc (k,σ)/2) := impact_sin v hr.le k σ
  have h₁ := mul_le_mul_of_nonneg_left
    (half_cos (show arc (k,σ) ∈ Icc 0 (π/2) from ⟨(arc_range k σ).1,ht.2⟩)) hr.le
  have h₂ := mul_le_mul_of_nonneg_left (cos_le_one (arc (k,σ)/2)) hr.le
  have h₃ := mul_le_mul_of_nonneg_left (sin_le_one (arc (k,σ)/2)) hr.le
  have h₄ := mul_le_mul_of_nonneg_left (half_sin (arc_range k σ)) hr.le
  have h₅ := (div_le_iff₀ hr).mp ht.1
  have hw' : L / (2*π) ≤ r.val * arc (k,σ) / (2*π) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hw'' : D ≤ L/(2*π) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have he : r.val * (arc (k,σ)/π) = 2 * (r.val * arc (k,σ) / (2*π)) := by ring
  have hq : r.val * arc (k,σ) / (2*π) ≤ ‖q.2‖ := by
    linarith [norm_sub_le q.2 p.2]
  refine ⟨by linarith [norm_sub_le q.1 p.2],?_,hq,hw'.trans hq,?_⟩
  · linarith [(le_abs_self _).trans (abs_norm_sub_norm_le q.1 p.2)]
  · linarith [(le_abs_self _).trans (abs_norm_sub_norm_le q.2 p.2)]

end P23081.V3

