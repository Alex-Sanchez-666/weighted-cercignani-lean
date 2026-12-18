import CorePositive
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def unitize (g : Vel d → ℝ) := (∫ x, g x)⁻¹ • g

variable {g : Vel d → ℝ} {K : ℝ}

lemma Decays.power_int (h : Decays g 0 (2+(d+1)) K) (hm : Measurable g)
    (hp : ∀ x, 0 ≤ g x) : Integrable g ∧ Integrable (fun x => ‖x‖^2*g x) := by
  have hi := (algebraic_int (Nat.lt_succ_self d)).const_mul K
  have ht (x : Vel d) : (1+‖x‖)^2 * g x ≤ K * algebraic (d+1) x := by
    simpa using h.pay (n:=2) x
  constructor
  · apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hp _)]
    exact (le_mul_of_one_le_left (hp _) (one_le_pow₀
      (le_add_of_nonneg_right (norm_nonneg _)))).trans (ht _)
  · apply hi.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp _))]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x)
      (le_add_of_nonneg_left zero_le_one) 2) (hp x)).trans (ht _)

lemma normalizer_positive (hi : Integrable g) (hp : ∀ x, 0 < g x) : 0 < ∫ x, g x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi]
  apply lt_of_lt_of_le (volBall_pos d zero_lt_one)
  exact measure_mono fun x _ => (hp x).ne'

lemma population_unit (h : Decays g 0 (2+(d+1)) K) (hm : Continuous g)
    (hp : ∀ x, 0 < g x) (he : ∀ x, g (-x) = g x) :
    0 < (∫ x, g x)⁻¹ ∧ ∃ e, Population (unitize g) e := by
  have hn : ∀ x, 0 ≤ g x := fun x => (hp x).le
  obtain ⟨hi,hj⟩ := h.power_int hm.measurable hn
  have hx := normalizer_positive hi hp
  let c := (∫ x, g x)⁻¹
  have hc : 0 < c := inv_pos.mpr hx
  have hs : Stats g (∫ x, g x) (∫ x, ‖x‖^2 * g x) :=
    ⟨hm.measurable,hn,hi,rfl,hj,rfl⟩
  have ht := hs.scaled hc.le
  rw [show c * (∫ x, g x) = 1 from inv_mul_cancel₀ hx.ne'] at ht
  obtain ⟨u,_,hu⟩ := (isCompact_closedBall (0:Vel d) 1).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ hm.continuousOn
  refine ⟨hc,_,ht,fun x => mul_pos hc (hp _),?_,?_,?_⟩
  · intro x; simp only [unitize,Pi.smul_apply,he]
  · exact mul_nonneg hc.le (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hn x))
  exact ⟨c * g u,mul_pos hc (hp _),fun x h => mul_le_mul_of_nonneg_left
    (hu (show x ∈ Metric.closedBall (0:Vel d) 1 by simpa [Metric.mem_closedBall] using h)) hc.le⟩

end P23081.V3

