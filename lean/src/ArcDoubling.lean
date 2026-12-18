import ArcAverage
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace

lemma orbit_triangle {Z : Dir d → ℝ} (hm : Measurable Z) (x y z : Dir d) :
    orbit (inc Z) (x,z) ≤ 2 * (orbit (inc Z) (x,y) + orbit (inc Z) (y,z)) := by
  have h : Measurable (fun Q : Iso d => inc Z (spinPair Q⁻¹ (x,y))) :=
    (inc_meas hm).comp (orbit_cont.measurable.comp (measurable_const.prodMk measurable_id))
  rw [orbit,orbit,orbit,← lintegral_add_left h,← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono (fun Q => inc_tri Z (turn Q⁻¹ x) (turn Q⁻¹ y) (turn Q⁻¹ z))

lemma GreatCircle.energy_shift (c : GreatCircle d) {Z : Dir d → ℝ} (hm : Measurable Z) (x y : ℝ) :
    orbit (inc Z) (c.atAngle x,c.atAngle y) = c.energy Z (y-x) := by
  apply orbit_same (inc_meas hm)
  have he := c.chord 0 (y-x)
  rw [c.zero,sub_zero] at he
  exact (c.chord x y).trans he.symm

lemma GreatCircle.energy_double (c : GreatCircle d) {Z : Dir d → ℝ} (hm : Measurable Z) (x : ℝ) :
    c.energy Z (2*x) ≤ 4 * c.energy Z x := by
  refine (orbit_triangle hm c.a (c.atAngle x) (c.atAngle (2*x))).trans ?_
  rw [c.energy_shift hm,show 2*x-x=x by ring]
  unfold energy
  exact le_of_eq (by ring)

end P23081.V3

