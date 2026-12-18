import RatioCap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def distant (g : Vel d → ℝ) (R : ℝ) :=
  {v | R < ‖v‖}.indicator g
def RatioBound (f g : Vel d → ℝ) (R A : ℝ) (D : ℝ → ℝ) :=
  ∀ v, 0 < f v → logRatio f v ≤
    coreFee d A R * D (max 1 ‖v‖) + coreFee d A R * ((max 1 ‖v‖)^2 * distant g R v)
      + logFee A (f v)

variable {f g : Vel d → ℝ} {R A : ℝ} {D : ℝ → ℝ}

lemma ratio_charge (hv : ∀ s, 1 ≤ s → 1 ≤ D s) (hA : 2 ≤ A)
    (hR : 1 ≤ R) (hh : ∀ v, R < ‖v‖ → 0 < f v →
      logRatio f v ≤ coreFee d A R * D ‖v‖ + coreFee d A R * (‖v‖^2 * g v)
        + logFee A (f v)) : RatioBound f g R A D := by
  intro v hf
  rcases le_or_gt ‖v‖ R with h|h
  · refine (ratio_core hA hf h).trans ?_
    simp only [distant,indicator_of_notMem (show v ∉ {v | R < ‖v‖} from not_lt.mpr h),
      mul_zero,add_zero]
    apply add_le_add_right
    exact le_mul_of_one_le_right (by linarith [core_large d hA R]) (hv _ (le_max_left _ _))
  rw [max_eq_right (hR.trans h.le),distant,indicator_of_mem (show v ∈ {v | R < ‖v‖} from h)]
  exact hh v h hf

lemma ratio_free (f : Vel d → ℝ) (hA : 2 ≤ A) (hR : 1 ≤ R) :
    RatioBound f (hotLog f) R A id := by
  apply ratio_charge (fun _ h => h) hA hR
  intro v hv hf
  have hs := hR.trans hv.le
  have hb := core_large d hA R
  have hh : 0 ≤ coreFee d A R := by linarith
  by_cases hu : v ∈ overRatio f
  · rw [hotLog,indicator_of_mem hu,mul_one]
    exact (ratio_tail hA hf hs R).trans (add_le_add (le_add_of_nonneg_left
      (mul_nonneg hh (norm_nonneg v))) le_rfl)
  have hv' : f v ≤ ‖v‖^2 * maxwell v := not_lt.mp hu
  have hi := log_le_log (div_pos hf (maxwell_pos v)) ((div_le_iff₀ (maxwell_pos v)).mpr hv')
  rw [Real.log_pow,Nat.cast_ofNat] at hi
  rw [hotLog,indicator_of_notMem hu,mul_zero,mul_zero,add_zero]
  refine hi.trans (le_add_of_le_of_nonneg ?_ (logFee_pos hA _))
  nlinarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hs)]

lemma ratio_exp (f : Vel d → ℝ) (hA : 2 ≤ A) (hR : 1 ≤ R) :
    RatioBound f (share f) R A (fun _ => 1) := by
  apply ratio_charge (fun _ _ => le_rfl) hA hR
  intro v hv hf
  have hs := hR.trans hv.le
  have hb := core_large d hA R
  have hu := logFee_pos hA (f v)
  rw [mul_one]
  by_cases he : v ∈ overLog f
  · rw [scaled_share he hs]
    rcases le_total (logRatio f v) (‖v‖^2) with h|h
    · rw [min_eq_left h]
      have hl : 16 ≤ logRatio f v := he
      nlinarith
    · rw [min_eq_right h]
      exact (ratio_tail hA hf hs R).trans (add_le_add (le_add_of_nonneg_left
        (by linarith)) le_rfl)
  rw [share,indicator_of_notMem he,mul_zero,mul_zero,add_zero]
  have hl : logRatio f v < 16 := lt_of_not_ge he
  linarith

end P23081.V3

