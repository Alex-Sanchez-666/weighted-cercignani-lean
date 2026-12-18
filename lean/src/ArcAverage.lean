import SpinAverageV3
import GreatCircle
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace

def GreatCircle.energy (c : GreatCircle d) (Z : Dir d → ℝ) (θ : ℝ) :=
  orbit (inc Z) (c.a,c.atAngle θ)

variable {Z : Dir d → ℝ}

lemma GreatCircle.energy_meas (c : GreatCircle d) (hZ : Measurable Z) :
    Measurable (c.energy Z) :=
  (orbit_meas (inc_meas hZ)).comp (measurable_const.prodMk c.cont.measurable)

lemma GreatCircle.energy_arc (c : GreatCircle d) (hZ : Measurable Z) (p : Pair d) :
    orbit (inc Z) p = c.energy Z (V3.arc p) := by
  apply orbit_same (inc_meas hZ)
  rw [← cos_arc,← cos_arc,c.arc (arc_range _ _)]

lemma orbit_factor {G : Pair d → ℝ≥0∞} {a : ℝ → ℝ≥0∞}
    (hg : Measurable G) (p : Pair d) :
    orbit (fun y => a (arc y) * G y) p = a (arc p) * orbit G p := by
  simp only [orbit,arc_spinPair]
  exact lintegral_const_mul _ (hg.comp
    (orbit_cont.measurable.comp (measurable_const.prodMk measurable_id)))

def arcFactor (d : ℕ) := surf d univ * area d

theorem orbit_form (hd : 2 ≤ d) (c : GreatCircle d) (hZ : Measurable Z)
    {b : ℝ → ℝ} (hb : Measurable b) :
    form (foldB b) Z = arcFactor d * ∫⁻ θ, c.energy Z θ ∂beta d b := by
  have hm : Measurable (fun p : Pair d => foldB b (arc p) * inc Z p) :=
    ((foldB_meas hb).comp arc_cont.measurable).mul (inc_meas hZ)
  unfold form edge
  rw [← lintegral_prod _ hm.aemeasurable,← orbit_integral hm,lintegral_prod _ (orbit_meas hm).aemeasurable]
  simp_rw [orbit_factor (a := foldB b) (inc_meas hZ),c.energy_arc hZ]
  have he (k : Dir d) :
      (∫⁻ σ, foldB b (arc (k,σ)) * c.energy Z (arc (k,σ)) ∂surf d) =
        area d * ∫⁻ θ, c.energy Z θ ∂beta d b := by
    simp_rw [mul_comm (foldB b _)]
    exact beta_int hd hb k (c.energy_meas hZ)
  simp_rw [he]
  rw [lintegral_const,arcFactor]
  ac_rfl

end P23081.V3

