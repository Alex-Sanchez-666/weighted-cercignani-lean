import BathBound
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def tollLeg (T : Vel d → ℝ) (p : Phase d) :=
  ENNReal.ofReal (maxwell p.1 * T p.1) * ENNReal.ofReal (bathWeight p.2)

def tollPair (T : Vel d → ℝ) (p : Phase d) := tollLeg T p + tollLeg T p.swap

def totalToll (P : ℝ → ℝ) (T : Vel d → ℝ) :=
  ∫⁻ x, wt P ‖x‖ * ENNReal.ofReal (maxwell x * T x)

variable {P : ℝ → ℝ} {γ : ℝ} {T : Vel d → ℝ}

@[fun_prop] lemma leg_meas (ht : Measurable T) : Measurable (tollLeg T) := by
  unfold tollLeg; fun_prop
@[fun_prop] lemma pair_meas (ht : Measurable T) : Measurable (tollPair T) := by
  unfold tollPair; fun_prop

theorem invoice_sym (h : Profile P) (ht : Measurable T) :
    invoice P (tollPair T) = 2 * invoice P (tollLeg T) := by
  have hm : Measurable (fun p => ENNReal.ofReal (P (radius p)) * tollLeg T p) := ((h.meas.comp radius_cont.measurable).ennreal_ofReal).mul (leg_meas ht)
  rw [invoice,two_mul]
  simp only [tollPair,mul_add]
  rw [lintegral_add_left hm]
  congr 1
  rw [invoice]
  have he := lintegral_map (μ:=(volume : Measure (Phase d))) hm (show Measurable (@Prod.swap (Vel d) (Vel d)) from measurable_swap)
  rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl,
    Measure.prod_swap] at he
  refine Eq.trans ?_ he.symm
  apply lintegral_congr; intro p
  simp [radius,norm_sub_rev p.1 p.2]

theorem Mild.bill [NeZero d] (h : Mild γ P) (hg : -(d:ℝ) < γ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ T : Vel d → ℝ, Measurable T →
      invoice P (tollPair T) ≤ K * totalToll P T := by
  obtain ⟨C,hc,hu⟩ := h.partner hg
  refine ⟨2*C,by finiteness,?_⟩
  intro T ht
  rw [invoice_sym h.toProfile ht,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  have hm : Measurable (fun p => ENNReal.ofReal (P (radius p)) * tollLeg T p) := ((h.meas.comp radius_cont.measurable).ennreal_ofReal).mul (leg_meas ht)
  rw [invoice,show (volume : Measure (Phase d)) = volume.prod volume from rfl,
    lintegral_prod _ hm.aemeasurable,totalToll,← lintegral_const_mul' _ _ hc]
  apply lintegral_mono; intro x
  dsimp only [radius,tollLeg]
  rw [← mul_assoc C, mul_comm _ (ENNReal.ofReal (maxwell x * T x))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu x) (zero_le _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_of_eq; apply lintegral_congr; intro y; exact mul_left_comm _ _ _

end P23081.V3

