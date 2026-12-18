import AngularV3
open MeasureTheory Real Filter Topology
noncomputable section
namespace P23081.V3

def Below (w v : ℝ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, w r ≤ C * v r
def Comparable (w v : ℝ → ℝ) := Below w v ∧ Below v w
def power (q : ℝ) : ℝ → ℝ := fun r => r^q

theorem Below.trans {u v w} (h : Below u v) (k : Below v w) : Below u w := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨a*b, mul_pos ha hb, ?_⟩
  filter_upwards [h,k] with x hx kx
  rw [mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left kx ha.le)

theorem Comparable.test {v w} (h : Comparable v w) (u) : Below u v ↔ Below u w :=
  ⟨fun k => k.trans h.1, fun k => k.trans h.2⟩

theorem power_test (q p : ℝ) : Below (power q) (power p) ↔ q ≤ p := by
  constructor
  · rintro ⟨C,_,h⟩
    by_contra! hp
    obtain ⟨r,hr,h1,h2⟩ := (h.and ((eventually_gt_atTop (0:ℝ)).and
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_gt_atTop C)))).exists
    change C < r^(q-p) at h2
    rw [Real.rpow_sub h1] at h2
    exact (not_lt.mpr hr) ((lt_div_iff₀ (Real.rpow_pos_of_pos h1 p)).mp h2)
  · intro h
    refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hr h

-- A logarithmic loss has no effect on the closed set of admissible powers.
def PowerScale (v : ℝ → ℝ) (p : ℝ) :=
  Below (power p) v ∧ ∀ ε : ℝ, 0 < ε → Below v (power (p+ε))

theorem PowerScale.test {v p} (h : PowerScale v p) (q) : Below (power q) v ↔ q ≤ p := by
  constructor
  · intro k
    by_contra! hp
    have a := (power_test _ _).mp (k.trans (h.2 ((q-p)/2) (by linarith)))
    linarith
  · exact fun hp => ((power_test _ _).mpr hp).trans h.1

theorem log_scale_power (p b : ℝ) (hb : 0 ≤ b) :
    PowerScale (fun r => r^p * (log r)^b) p := by
  constructor
  · refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop (exp 1)] with r hr
    have hh := log_le_log (exp_pos 1) hr
    rw [log_exp] at hh
    rw [one_mul]
    exact le_mul_of_one_le_right (Real.rpow_nonneg ((exp_pos 1).le.trans hr) p)
      (Real.one_le_rpow hh hb)
  · intro ε he
    refine ⟨1,one_pos,?_⟩
    have ho := (isLittleO_log_rpow_rpow_atTop b he).bound (by norm_num : (0:ℝ) < 1)
    filter_upwards [ho,eventually_gt_atTop (1:ℝ)] with r hr h1
    have hp : 0 < r := by linarith
    simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (log_nonneg h1.le) b),
      abs_of_nonneg (Real.rpow_nonneg hp.le ε)] at hr
    unfold power
    rw [one_mul,Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hp.le p)

def exactTest (cost w : ℝ → ℝ) := Below (power 0) cost ∧ Below w cost

theorem sublevel_power_test {cost : ℝ → ℝ} {γ ν : ℝ}
    (h : PowerScale cost (γ+ν-2)) (q : ℝ) :
    exactTest cost (power q) ↔ 2 ≤ γ+ν ∧ q ≤ γ+ν-2 := by
  rw [exactTest, h.test, h.test, sub_nonneg]

theorem gain_power {μ : Measure ℝ} {ν γ η : ℝ} (hη : η < 2)
    (h : Comparable (H μ) (power ν)) :
    Comparable (gain μ γ η) (power (γ+ν-2+(1-ν/2)*η)) := by
  have ht := tendsto_rpow_atTop (show 0 < 1-η/2 by linarith)
  have eq (r : ℝ) (hr : 0 < r) :
      power (γ+ν-2+(1-ν/2)*η) r = r^(γ+η-2) * power ν (r^(1-η/2)) := by
    unfold power
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    ring_nf
  constructor
  · obtain ⟨C,hC,h1⟩ := h.1
    refine ⟨C,hC,?_⟩
    filter_upwards [ht.eventually h1,eventually_gt_atTop (0:ℝ)] with r h2 hr
    rw [eq r hr, mul_left_comm, gain]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · obtain ⟨C,hC,h1⟩ := h.2
    refine ⟨C,hC,?_⟩
    filter_upwards [ht.eventually h1,eventually_gt_atTop (0:ℝ)] with r h2 hr
    rw [eq r hr, gain, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem gaussian_gain {μ : Measure ℝ} (hi : Integrable (fun θ : ℝ => θ^2) μ)
    (hm : 0 < ∫ θ : ℝ, θ^2 ∂μ) (γ : ℝ) :
    Comparable (gain μ γ 2) (power γ) := by
  have h := (positive_cost hi hm one_pos).1
  constructor
  · refine ⟨H μ 1,h,Eventually.of_forall fun r => ?_⟩
    simp [gain,power,mul_comm]
  · refine ⟨(H μ 1)⁻¹,inv_pos.mpr h,Eventually.of_forall fun r => ?_⟩
    simp [gain,power,mul_comm,h.ne']
end P23081.V3
