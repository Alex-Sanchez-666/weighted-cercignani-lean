import GasEquiv
import SharpThreshold
import PhiFloor
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a L : ℝ} {f : Density d}

theorem Capped.log_bound (h : Capped L f) (hd : 2 ≤ d) (hl : 1 < L) :
    (∫ x, signedInfo f x) ≤ log L ∧ entropy (power 0) f ≤ ENNReal.ofReal (log L) := by
  obtain ⟨hi,he,_⟩ := (h.gas hd hl).signed_info
  have hu : (∫ x, signedInfo f x) ≤ ∫ x, f x * log L := by
    apply integral_mono_ae hi (h.massInt.mul_const _)
    filter_upwards [h.top] with x hx
    unfold signedInfo
    rcases (h.pos x).eq_or_lt with h₁|h₁
    · simp [← h₁]
    exact mul_le_mul_of_nonneg_left (log_le_log (div_pos h₁ (maxwell_pos _))
      ((div_le_iff₀ (maxwell_pos _)).mpr hx)) h₁.le
  rw [integral_mul_const,h.mass,one_mul] at hu
  rw [he]
  exact ⟨hu,ENNReal.ofReal_le_ofReal hu⟩

theorem Capped.equivalent (h : Capped L f) (hl : 1 < L) :
    ∀ᵐ x, deviation f x ^ 2 ≤ compensated f x ∧
      compensated f x ≤ (9 + 4 * log L) * deviation f x ^ 2 := by
  filter_upwards [h.top] with x hx
  refine ⟨?_,bounded_ratio_phi hl (maxwell_pos x) (h.pos x) hx⟩
  have hp := maxwell_pos x
  have hh := mul_le_mul_of_nonneg_left (phi_sqrt_floor (div_nonneg (h.pos x) hp.le)) hp.le
  apply le_trans _ hh
  rw [Real.sqrt_div (h.pos x)]
  have he : √(maxwell x) * (√(f x) / √(maxwell x) - 1) = deviation f x := by
    rw [mul_sub,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne',mul_one,deviation]
  rw [← he,mul_pow,Real.sq_sqrt hp.le]

theorem capped_every_gaussian [NeZero d] (ha : a < 1/2) (hl : 1 < L) :
    ∃ M : ℝ, ∀ f : Density d, Capped L f → moment a 2 f ≤ ENNReal.ofReal M := by
  let c := L * (2*π)^(-(d:ℝ)/2)
  have hp := zero_lt_one.trans hl
  have hc : 0 < c := by unfold c; positivity
  have hi := (gauss_int (d:=d) (show 0 < 1/2-a by linarith)).const_mul c
  refine ⟨_,fun f hf => le_trans ?_ (ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => mul_nonneg hc.le (exp_pos _).le)).symm.le⟩
  apply lintegral_mono_ae
  filter_upwards [hf.top] with x hx
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_two]
  refine (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq ?_
  unfold maxwell c
  rw [← mul_assoc L, mul_left_comm,← exp_add]
  congr 2
  ring


end P23081.V3

