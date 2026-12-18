import Relaxation
import SharpThreshold
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def kineticExponent (s : ℝ) := (s-5)/(s-1)
def angularExponent (s : ℝ) := 2/(s-1)
def criticalOrder (s : ℝ) := (s+1)/(s-2)
def inverseGain (s η : ℝ) := ((s-2)*η-(s+1))/(s-1)

variable {s η : ℝ}

lemma inverse_exponents (hs : 2 < s) :
    -((3:ℕ):ℝ) < kineticExponent s ∧ angularExponent s ∈ Ioo 0 2 ∧
    kineticExponent s + angularExponent s = (s-3)/(s-1) ∧
    kineticExponent s + angularExponent s ∈ Ioo (-1) 1 := by
  have hi : 0 < s-1 := by linarith
  unfold kineticExponent angularExponent
  rw [← add_div,show s-5+2 = s-3 by ring]
  norm_num [mem_Ioo,lt_div_iff₀ hi,div_lt_iff₀ hi]
  (repeat' apply And.intro) <;> linarith

lemma inverse_index (hs : 2 < s) (η : ℝ) :
    kineticExponent s + angularExponent s - 2 + (1-angularExponent s/2)*η =
    inverseGain s η := by
  have hi : 0 < s-1 := by linarith
  unfold kineticExponent angularExponent inverseGain
  field_simp
  ring

lemma inverse_zero (hs : 2 < s) : 0 ≤ inverseGain s η ↔ criticalOrder s ≤ η := by
  have hi : 0 < s-1 := by linarith
  rw [inverseGain,criticalOrder,le_div_iff₀ hi,div_le_iff₀ (sub_pos.mpr hs)]
  constructor <;> intro h <;> linarith

theorem critical_powers (hs : 2 < s) :
    1 < criticalOrder s ∧ (criticalOrder s ≤ 2 ↔ 5 ≤ s) ∧
    (criticalOrder s = 2 ↔ s = 5) := by
  have h := sub_pos.mpr hs
  rw [criticalOrder,lt_div_iff₀ h,div_le_iff₀ h,div_eq_iff h.ne']
  constructor
  · linarith
  constructor <;> constructor <;> intro he <;> linarith

lemma order_shift (hs : 2 < s) : criticalOrder s = 1 + 3/(s-2) := by
  have h := sub_pos.mpr hs
  rw [criticalOrder]; field_simp; ring

theorem order_decreases : StrictAntiOn criticalOrder (Ioi 2) := by
  intro x hx y hy h
  rw [order_shift hx,order_shift hy]
  rw [add_lt_add_iff_left]
  exact div_lt_div_of_pos_left (by norm_num) (sub_pos.mpr hx) (by linarith)

theorem order_tends : Tendsto criticalOrder atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => x-2) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    filter_upwards [eventually_ge_atTop (y+2)] with x hx
    linarith
  have hu := (tendsto_const_nhds (x:=(3:ℝ))).div_atTop ht
  have hi := (tendsto_const_nhds (x:=(1:ℝ))).add hu
  rw [add_zero] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  exact (order_shift hx).symm

end P23081.V3

