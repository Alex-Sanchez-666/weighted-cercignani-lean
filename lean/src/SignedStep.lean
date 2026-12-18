import SignedPath
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {γ : ℝ} {b : Kernel}
theorem AngularFamily.lin_step (a : AngularFamily d b) (h : Profile (rawA d b γ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ N : ℕ, ∀ L, admissibleL d L →
    ∀ n : ℝ≥0∞, ∀ {f : Vel d → ℝ}, Measurable f →
      farCost f (capWt (rawA d b γ) n) (8*L) ≤
        price d C L * dirForm (coupled γ b) (changePair f) +
        leakage d N C L * fullCost f (capWt (rawA d b γ) n) := by
  haveI : NeZero d := ⟨by have := a.dim; omega⟩
  obtain ⟨C,_,hc,N,hN⟩ := h.weights d
  refine ⟨C,hc,N,?_⟩
  intro L hL n f hf
  have hmc : Capped 2 (maxwell (d:=d)) := ⟨M_normal,
    fun x => (maxwell_pos _).le,Eventually.of_forall fun x => by linarith [maxwell_pos x]⟩
  have hm := hmc.gas a.dim (by norm_num)
  obtain ⟨hl,hd,hld⟩ := hL
  have hk := lin_tail a γ (hN n L (8*L) hl le_rfl) hc hl
    (by linarith : 8*bath d ≤ 8*L) le_rfl hld hf
    (h.cap_meas n) (h.band_meas n L) (residual_meas _ _) (band_raw_bound d γ n hl)
  rw [residual_total] at hk
  refine le_trans (le_mul_of_one_le_left' hm.bath_one) ?_
  rw [mul_assoc,mul_comm (slowMass (maxwell (d:=d)) (bath d))]
  refine (mul_le_mul_of_nonneg_left hk (zero_le 2)).trans ?_
  unfold price leakage
  rw [mul_add,← mul_assoc 2 (C*4*pathPrice d L),← mul_assoc 2 (C*4*(2*residualRate d N (8*L) + C * escaped (maxwell (d:=d)) L))]
  have hh := hm.escape_bound (by linarith : 0 < L)
  gcongr


end P23081.V3

