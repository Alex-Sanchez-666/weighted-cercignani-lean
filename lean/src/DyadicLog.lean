import AngleIncrement
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a s : ℝ}

lemma near_dyadic (a : ℝ) (hs : 2 ≤ s) (hl : 1 ≤ log s) {θ : ℝ}
    (ht : θ ∈ Ioc (2*s)⁻¹ s⁻¹) :
    nearPower 0 a θ ≤ 2*s*(2^|a| *(log s)^a) := by
  have hp : 0 < s := by linarith
  have ht' := lt_trans (show 0 < (2*s)⁻¹ by positivity) ht.1
  have hlo : s ≤ θ⁻¹ := (le_inv_comm₀ hp ht').mpr ht.2
  have hhi : θ⁻¹ ≤ 2*s := (inv_le_comm₀ ht' (by positivity)).mpr ht.1.le
  have hu := log_le_log hp hlo
  have hv := log_le_log (inv_pos.mpr ht') (hhi.trans (show 2*s ≤ s^2 by nlinarith))
  rw [log_pow,Nat.cast_ofNat] at hv
  rw [nearPower,sub_zero,Real.rpow_neg_one]
  apply mul_le_mul hhi _ (Real.rpow_nonneg (by linarith) _) (by positivity)
  exact power_close _ (hl.trans hu) hl hv (by linarith)

theorem dyadic_model (a : ℝ) (hs : 2 ≤ s) (hl : 1 ≤ log s) :
    modelCount 0 a s⁻¹ (2*s) ≤ 2^|a| * (log s)^a := by
  have hp : 0 < s := by linarith
  have hi : s⁻¹ ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, (inv_lt_one₀ hp).mpr (by linarith)⟩
  have hh : (s⁻¹)⁻¹ < 2*s := by rw [inv_inv]; linarith
  have hh' : (2*s)⁻¹ ≤ s⁻¹ :=
    (inv_le_inv₀ (by positivity) hp).mpr (by linarith)
  have hj := (near_int 0 a hi hh).mono_set Ioc_subset_Icc_self
  rw [modelCount_eq _ _ hi hh,segmentCost]
  simp only [mul_one]
  refine (setIntegral_mono_on hj (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)) measurableSet_Ioc
    (fun _ ht => near_dyadic a hs hl ht)).trans ?_
  rw [setIntegral_const,smul_eq_mul,MeasureTheory.measureReal_def,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hh')]
  apply le_of_eq
  field_simp
  ring

end P23081.V3

