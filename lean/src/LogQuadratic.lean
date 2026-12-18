import BorderCount
import TableProfiles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {b : ℝ → ℝ} {γ H₀ u : ℝ}

theorem NearLog.border_orders (ha : NearLog d b 2 (-2) u 1 1) :
    Comparable (H (beta d b)) (powLog 2 (-1)) ∧
    Comparable (J (beta d b)) (powLog 2 (-1)) := by
  have hj := ha.orders (by norm_num)
  have hk : Below (powLog 2 (-2)) (powLog 2 (-1)) := by rw [powLog_order]; norm_num
  obtain ⟨c,hc,hb⟩ := hj.1.1.trans hk
  have hh : Comparable (H (beta d b)) (powLog 2 (-1)) := by
    constructor
    · refine ⟨1+c,by positivity,?_⟩
      filter_upwards [hb,eventually_gt_atTop u⁻¹] with s hs ht
      rw [ha.border_count ht,add_mul,one_mul]
      exact add_le_add le_rfl hs
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_gt_atTop u⁻¹] with s ht
    rw [ha.border_count ht,one_mul]
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => countStep_nn _))
  refine ⟨hh,ha.add_counts hh.1 (hj.2.1.trans hk),hh.2.trans ⟨2,by norm_num,?_⟩⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  linarith [(angular_bounds ha.second s).1]

theorem NearLog.borderkinetic (ha : NearLog d b 2 (-2) u 1 1) (γ : ℝ) :
    Comparable (quotientCost (K (beta d b) γ)) (powLog γ (-1)) := by
  have ht := (ha.table ha.border_orders.1 ha.border_orders.2 γ).2
  simpa using ht.chain (ramp_powLog (γ-2) 2 (-1))

theorem NearLog.strong_border (ha : NearLog d b 2 (-2) u 1 1)
    (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (product γ b) (fun _ => 1) ↔ 0 < γ := by
  rw [ha.logarithmic_criterion ha.border_orders.2 hg h₀]
  constructor
  · rintro (h|⟨_,h⟩) <;> linarith
  · intro h; left; linarith
end P23081.V3

