import LogCriticalLine
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {θ r : ℝ}

def invLogPrim (θ : ℝ) := (log θ⁻¹)⁻¹
def invLogMoment (θ : ℝ) := nearPower 2 (-2) θ * θ^2

lemma invLog_cont (ht : θ ∈ Ioo (0:ℝ) 1) :
    HasDerivAt invLogPrim (invLogMoment θ) θ := by
  have ha := ht.1
  have hb := Real.log_pos ((one_lt_inv₀ ha).mpr ht.2)
  have hd := (((hasDerivAt_id' θ).inv ha.ne').log (inv_pos.mpr ha).ne').inv hb.ne'
  convert hd using 1
  unfold invLogMoment nearPower
  rw [show (-1:ℝ) - 2 = -(3:ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  norm_num
  field_simp

lemma invLog_at_zero : ContinuousWithinAt invLogPrim (Ici 0) 0 := by
  rw [show Ici (0:ℝ) = insert 0 (Ioi 0) by ext x; simp [le_iff_eq_or_lt,eq_comm],continuousWithinAt_insert_self]
  change Tendsto invLogPrim _ (𝓝 (invLogPrim 0))
  rw [show invLogPrim 0 = 0 by simp [invLogPrim]]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

theorem invLog_integral (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn invLogMoment (Ioc 0 r) ∧
    (∫ θ in Ioc 0 r, invLogMoment θ) = (log r⁻¹)⁻¹ := by
  have hc : ContinuousOn invLogPrim (Icc 0 r) := by
    intro θ h
    rcases h.1.eq_or_lt with he|hp
    · subst θ; exact invLog_at_zero.mono Icc_subset_Ici_self
    exact (invLog_cont ⟨hp,h.2.trans_lt hr.2⟩).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Ioo 0 r, HasDerivAt invLogPrim (invLogMoment x) x :=
    fun _ h => invLog_cont ⟨h.1,h.2.trans hr.2⟩
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (by
    intro x hx
    have hp := hx.1
    have hq := Real.log_pos ((one_lt_inv₀ hp).mpr (hx.2.trans hr.2))
    unfold invLogMoment nearPower
    positivity)
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le hr.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr hi)]
  simp [invLogPrim]
end P23081.V3

