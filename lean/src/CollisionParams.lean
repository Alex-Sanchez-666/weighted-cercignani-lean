import ProductProfiles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev Params (d : ℕ) := Vel d × Radius × Pair d
def directions (d : ℕ) : Measure (Params d) :=
  volume.prod ((rays d).prod (surfPair d))

def event (x : Params d) : Event d :=
  (state x.1 x.2.1.val x.2.2.1,state x.1 x.2.1.val x.2.2.2)
def integrand (B : Kernel) (F : Event d → ℝ≥0∞) (x : Params d) :=
  ENNReal.ofReal (B x.2.1.val (arc x.2.2)) * F (event x)

variable {B : Kernel} {F : Event d → ℝ≥0∞}

@[fun_prop] theorem event_cont : Continuous (event (d:=d)) := by
  unfold event; exact (state_cont.comp (f:=fun x : Params d => (x.1,x.2.1.val,x.2.2.1)) (by fun_prop)).prodMk
    (state_cont.comp (f:=fun x : Params d => (x.1,x.2.1.val,x.2.2.2)) (by fun_prop))

theorem integrand_meas (hB : Measurable (uncurry B)) (hF : Measurable F) :
    Measurable (integrand B F) :=
  ((hB.comp ((measurable_snd.fst.subtype_val).prodMk
    (arc_cont.measurable.comp measurable_snd.snd))).ennreal_ofReal).mul
    (hF.comp event_cont.measurable)

theorem collisions_eq [NeZero d] (hB : Measurable (uncurry B)) (hF : Measurable F) :
    collisions B F = ∫⁻ x, integrand B F x ∂directions d := by
  have hm := integrand_meas hB hF
  rw [collisions_polar hB hF,directions,lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun v => (lintegral_prod _
    (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

end P23081.V3

