import PerturbPay
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ : ℝ} {b : ℝ → ℝ}

@[fun_prop] lemma tiltM_meas {g : Vel d → ℝ} (h : Measurable g) : Measurable (tiltM g) :=
  maxwell_cont.measurable.mul h

theorem Angular.perturb_upper (h : Angular d b) (hg : -(d:ℝ) < γ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {g T : Vel d → ℝ} {t : ℝ}, Measurable g → Measurable T →
      (∀ x, 0 ≤ T x) → moves g T → (∀ v, shiftRatio g t v ∈ Icc (1/2:ℝ) 2) →
      diss (product γ b) (tiltM (shiftRatio g t)) ≤
        K * ENNReal.ofReal (t^2) * totalToll (rawA d (fun _ => b) γ) T := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  let P := rawA d (fun _ => b) γ
  have hp : Mild γ P := (basic_charge d (fun _ => b)).mild h.family h.bounded
    (by intro θ; simp) (h.profiles γ).1
  obtain ⟨C,hC,hc⟩ := hp.bill hg
  have := area_fin d
  refine ⟨area d * (ENNReal.ofReal 32*C),by finiteness,?_⟩
  intro g T t hm ht hn hu hh
  have hs : Measurable (shiftRatio g t) := by unfold shiftRatio; fun_prop
  apply (Charged.upper (hu.charged hn hh) h.family (tiltM_meas hs)
    (measurable_const.mul (pair_meas ht)) γ).trans
  let a := ENNReal.ofReal (32*t^2)
  have he : invoice P (fun p => a * tollPair T p) = a * invoice P (tollPair T) := by
    rw [invoice,invoice,← lintegral_const_mul' _ _ (show a ≠ ⊤ from ENNReal.ofReal_ne_top)]
    exact lintegral_congr fun _ => mul_left_comm _ _ _
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc T ht) (zero_le a))
    (zero_le (area d))).trans_eq
  rw [show a = ENNReal.ofReal 32 * ENNReal.ofReal (t^2) by rw [← ENNReal.ofReal_mul (by norm_num)]]
  unfold P
  ac_rfl

end P23081.V3

