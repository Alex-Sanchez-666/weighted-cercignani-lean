import HeatDissipation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def heatScale (a R : ℝ) := (√(coldVar a R))⁻¹
def heatTest (a R : ℝ) : Vel d → ℝ := twoMix a R (heatScale a R)
def heatCeiling (d : ℕ) (a R : ℝ) :=
  -(d:ℝ)/2 * ((1-a)*log (coldVar a R) + a*log (R^2))

structure HeatTest (a R : ℝ) : Prop extends TwoHeat a R (heatScale a R) where
  small : a * R^2 ≤ 1/2

variable {a R : ℝ}

theorem heat_test (ha : 0 < a) (hr : 1 ≤ R) (hl : 1 ≤ log R) (hb : -4 * log R ≤ log a)
    (hk : a * R^2 ≤ 1/2) : HeatTest a R := by
  obtain ⟨hv,hu,_⟩ := variance_control ha.le hr hk
  have hp : 0 < coldVar a R := by linarith
  have hi := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  have hh : a < 1 := by linarith [le_mul_of_one_le_right ha.le (one_le_pow₀ hr (n:=2))]
  refine ⟨⟨⟨ha,hh⟩,hr,hl,hb,?_⟩,hk⟩
  rw [heatScale,one_le_inv₀ hi,inv_le_iff_one_le_mul₀ hi]
  constructor <;> nlinarith

lemma HeatTest.energy {d : ℕ} (h : HeatTest a R) :
    (1-a)*(d/(heatScale a R)^2) + a*(d/(R⁻¹)^2) = d := by
  obtain ⟨hv,_,he⟩ := variance_control h.mass.1.le h.radius h.small
  rw [heatScale,inv_pow,div_inv_eq_mul,Real.sq_sqrt (by linarith),inv_pow,div_inv_eq_mul]
  linear_combination (d:ℝ)*he

lemma HeatTest.stats [NeZero d] (h : HeatTest a R) :
    Stats (heatTest (d:=d) a R) 1 d := by
  have hi := ((cool_stats (d:=d) h.positive).scaled (sub_pos.mpr h.mass.2).le).add
    ((cool_stats (inv_pos.mpr h.warm)).scaled h.mass.1.le)
  rw [h.energy,show (1-a)*1+a*1=1 by ring] at hi
  exact hi

lemma HeatTest.ceiling (h : HeatTest a R) :
    heatCeiling d a R =
      (1-a)*(d*log (heatScale a R) + (d/(heatScale a R)^2-d)/2) +
        a*(d*log R⁻¹ + (d/(R⁻¹)^2-d)/2) := by
  obtain ⟨hv,_,_⟩ := variance_control h.mass.1.le h.radius h.small
  have he : log (heatScale a R) = -(log (coldVar a R)/2) := by
    rw [heatScale,Real.log_inv,Real.log_sqrt (by linarith)]
  rw [heatCeiling,he,Real.log_inv,Real.log_pow]
  push_cast
  linarith only [h.energy (d:=d)]
end P23081.V3

