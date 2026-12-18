import TwoProducts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def logRatio (f : Vel d → ℝ) (v : Vel d) := log (f v / maxwell v)
def overLog (f : Vel d → ℝ) := {v | 16 ≤ logRatio f v}
def share (f : Vel d → ℝ) :=
  (overLog f).indicator (fun v => min 1 (logRatio f v / ‖v‖^2))

variable {f : Vel d → ℝ} {a η R : ℝ}

@[fun_prop] theorem logRatio_meas (hf : Measurable f) : Measurable (logRatio f) := by
  unfold logRatio; fun_prop
lemma overLog_meas (hf : Measurable f) : MeasurableSet (overLog f) :=
  measurableSet_le measurable_const (logRatio_meas hf)
@[fun_prop] theorem share_meas (hf : Measurable f) : Measurable (share f) :=
  Measurable.indicator (by fun_prop) (overLog_meas hf)

lemma share_unit (f : Vel d → ℝ) (v : Vel d) : share f v ∈ Icc (0:ℝ) 1 := by
  by_cases he : v ∈ overLog f
  · rw [share,indicator_of_mem he]
    have hh : 16 ≤ logRatio f v := he
    exact ⟨le_min zero_le_one (div_nonneg (by linarith) (sq_nonneg _)),min_le_left _ _⟩
  · simp [share,he]

lemma log_active (hf : ∀ v, 0 ≤ f v) {v : Vel d} (hv : v ∈ overLog f) : 0 < f v := by
  rcases (hf v).eq_or_lt with h|h
  · have he : 16 ≤ logRatio f v := hv
    norm_num [logRatio,← h] at he
  · exact h

lemma ratio_identity (hf : ∀ v, 0 ≤ f v) {v : Vel d} (hv : v ∈ overLog f) :
    exp (logRatio f v) * maxwell v = f v := by
  rw [logRatio,exp_log (div_pos (log_active hf hv) (maxwell_pos v)),div_mul_cancel₀ _ (maxwell_pos _).ne']

lemma exp16 (x y : ℝ) (hy : 16 ≤ y) (hx : x ≤ y/2) : 16*exp (1+x) ≤ exp y := by
  have hh : (16:ℝ) ≤ exp 4 := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 4
    rw [← Real.exp_nat_mul] at ha
    norm_num at ha; exact ha
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]; linarith

theorem share_choice (hf : Measurable f) (hf' : ∀ v, 0 ≤ f v) (ha : 0 < a)
    (hu : η ≤ 2) (hR : 1 ≤ R) : Selection (momentCost η) (costSlope a) R f (share f) := by
  refine ⟨share_meas hf,share_unit f,?_⟩
  intro v hv hg r θ hr hx hθ
  have he : v ∈ overLog f := by
    by_contra hn; simp [share,hn] at hg
  have hh : 16 ≤ logRatio f v := he
  have hc := costSlope_pos ha
  have hc' : costSlope a ≤ 1/8 :=
    (min_le_left _ _).trans (by norm_num : (1:ℝ)/2048 ≤ 1/8)
  have ho : momentCost η r θ ≤ 4*‖v‖^2 := by
    have hi := Real.rpow_le_rpow_of_exponent_le hr hu
    rw [Real.rpow_two] at hi
    exact (min_le_left _ _).trans (hi.trans (by nlinarith))
  have ht : ‖v‖^2 * share f v ≤ logRatio f v := by
    rw [share,indicator_of_mem he,mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < ‖v‖))).mp (min_le_right _ _)
  have hi : momentCost η r θ * share f v ≤ 4*logRatio f v := by
    linarith [mul_le_mul_of_nonneg_right ho hg.le]
  refine le_trans (mul_le_mul_of_nonneg_right (exp16 _ _ hh ?_) (maxwell_pos v).le)
    (ratio_identity hf' he).le
  nlinarith [mul_le_mul_of_nonneg_left hi hc.le, mul_le_mul_of_nonneg_right hc' (by linarith : 0 ≤ logRatio f v)]

end P23081.V3

