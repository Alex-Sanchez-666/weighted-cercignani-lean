import PolarClass
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {ν γ η a : ℝ} {P Q : ℝ → ℝ}

lemma Comparable.sub_power (h : Comparable P Q) (ha : 0 < a) :
    Comparable (fun s => P (s^a)) (fun s => Q (s^a)) :=
  ⟨h.1.sub_power ha,h.2.sub_power ha⟩

lemma Comparable.factor (P : ℝ → ℝ) (ha : 0 < a) :
    Comparable (fun s => a * P s) P := by
  constructor
  · exact ⟨a,ha,Eventually.of_forall fun _ => le_rfl⟩
  exact ⟨a⁻¹,inv_pos.mpr ha,Eventually.of_forall fun x => by rw [inv_mul_cancel_left₀ ha.ne']⟩

lemma Comparable.quot (h : Comparable P Q) : Comparable (quotientCost P) (quotientCost Q) :=
  ⟨h.1.quotient,h.2.quotient⟩

lemma ramp_quot (γ : ℝ) (P : ℝ → ℝ) :
    Comparable (quotientCost (ramp γ P)) (ramp (γ-2) P) := by
  apply Comparable.same
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [quotientCost,ramp,ramp,Real.rpow_sub hx,Real.rpow_two,div_mul_eq_mul_div]

theorem Angular.table (h : Angular d b)
    (hh : Comparable (H (beta d b)) P) (hj : Comparable (J (beta d b)) Q) (γ : ℝ) :
    Comparable (A (beta d b) γ) (ramp γ P) ∧
    Comparable (quotientCost (K (beta d b) γ)) (ramp (γ-2) Q) := by
  obtain ⟨ha,hk⟩ := h.profiles γ
  have h₁ : Comparable (A (beta d b) γ) (ramp γ (H (beta d b))) :=
    ⟨ha.shift_cmp.2,ha.shift_cmp.1⟩
  have h₂ : Comparable (K (beta d b) γ) (ramp γ (J (beta d b))) :=
    ⟨hk.shift_cmp.2,hk.shift_cmp.1⟩
  exact ⟨h₁.chain (hh.ramp γ), (h₂.chain (hj.ramp γ)).quot.chain (ramp_quot _ _)⟩

theorem border_gain (h : PowerAngular d b 0) (he : η < 2) (γ : ℝ) :
    Comparable (gain (beta d b) γ η) (ramp (γ+η-2) log) := by
  have ha : 0 < 1-η/2 := by linarith
  have hi := (count_at_zero h).sub_power ha
  have hj : Comparable (fun s => log (s^(1-η/2))) (fun s => (1-η/2)*log s) := by
    apply Comparable.same
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact Real.log_rpow hs _
  exact (hi.chain (hj.chain (Comparable.factor _ ha))).ramp (γ+η-2)

end P23081.V3

