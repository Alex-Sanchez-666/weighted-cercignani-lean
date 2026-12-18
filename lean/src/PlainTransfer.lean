import PlainReversal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ} {b : Kernel} {γ R L : ℝ} {N : ℕ} {C : ℝ≥0∞}

theorem plain_budget (a : AngularFamily d b) (hL : admissibleL d L) (hR : 8*L ≤ R)
    (hf : ∀ v, 0 ≤ f v) (hA : Transfers (rawA d b γ) d N C L R) :
    Budget b logCost γ f (burnt f R (fun _ => 1)) (plainIn (rawA d b γ) f C L R)
      (plainOut (rawA d b γ) f C R) (ENNReal.ofReal (2/smallFactor)) := by
  intro v r k σ ha
  set p := state v r.val k
  set y := state v r.val σ
  by_cases hp : active f R (fun _ => 1) p
  swap
  · rw [inactive hp,mul_zero]; exact zero_le _
  have hD : 8*bath d ≤ R := by linarith [hL.2.1]
  obtain ⟨_,_,hx,hy⟩ := far_state hD hR r hp.pair
  have hr : R/2 < r.val := by linarith [hp.1]
  have hu := (log_charge d b).pos (θ:=arc (k,σ)) r.property
  have hw := ENNReal.ofReal_pos.mpr (a.raw_pos γ r.property).1
  rcases lt_or_ge (r.val * arc (k,σ)) L with hh|hh
  · apply le_add_left
    apply refund hw.ne' ENNReal.ofReal_ne_top
    refine le_trans ?_ (mul_le_mul_of_nonneg_left le_self_add (zero_le _))
    exact plain_in hA hL.1 hR hr (by linarith) (by linarith) hp hh
      (mul_nonneg r.property.le ha.1.le) ((log_charge d b).upper r.property)
  · have ht : arc (k,σ) ∈ Icc (L/r.val) (π/2) :=
      ⟨(div_le_iff₀ r.property).mpr (by linarith),ha.2⟩
    obtain ⟨hy₁,hy₂,hy₃,_,_⟩ := fast_bounds hD hR hL.2.2 r hp.pair ht
    rw [hp.value hf hu,mul_one]
    refine (uncentered_jump (mul_nonneg (hf _) (hf _)) (mul_nonneg (hf y.1) (hf y.2))
      smallFactor_pos hu).trans (add_le_add le_rfl ?_)
    apply refund hw.ne' ENNReal.ofReal_ne_top
    have he : unitCost r.val (arc (k,σ)) = 1 := by
      rw [unitCost,← mul_pow]
      exact min_eq_left (one_le_pow₀ (hL.1.trans hh))
    rw [he,ENNReal.ofReal_one,one_mul]
    exact le_add_left (plain_out hA hL.1 hR hr hy₁ hy₂ ha hh hy₃ hf)

end P23081.V3

