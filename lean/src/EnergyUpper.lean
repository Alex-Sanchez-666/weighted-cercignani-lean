import EnergyLower
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {B : Kernel} {P : ℝ → ℝ} {H₀ D₀ R : ℝ}

lemma pay_outside (hr : 1 ≤ R) (hp : ∀ s, R ≤ s → 0 ≤ quotientCost P s)
    (f : Vel d → ℝ) :
    ENNReal.ofReal (lowerTail (quotientCost P) R) * tailEnergy R f ≤ farMass P f R := by
  have hh : ∀ x ∈ quotientCost P '' Ici R, 0 ≤ x := by
    rintro _ ⟨s,hs,rfl⟩; exact hp s hs
  have hl : 0 ≤ lowerTail (quotientCost P) R := le_csInf (nonempty_Ici.image _) hh
  rw [energy_far f hr,farMass,farMass,offBall,offBall,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  by_cases hx : R < ‖x‖
  · have ht := hr.trans hx.le
    have hu : lowerTail (quotientCost P) R ≤ quotientCost P ‖x‖ :=
      csInf_le ⟨0,hh⟩ (mem_image_of_mem _ (mem_Ici.mpr hx.le))
    simp only [tailFn,indicator_of_mem (show x ∈ {x | R < ‖x‖} from hx),wt,
      max_eq_right ht,power,Real.rpow_two,← mul_assoc,← ENNReal.ofReal_mul hl]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le ht))).mp hu))
      (zero_le _)
  simp [tailFn,hx]

lemma energy_upper (h : TailSmall B (farMass (d:=d) P))
    (hp : ∀ᶠ s in atTop, 0 ≤ quotientCost P s) (H₀ D₀ : ℝ) :
    Below (energyCeiling d B H₀ D₀) (tailScale (quotientCost P)) := by
  obtain ⟨r,hr,C,hC,hcost⟩ := h 1 zero_lt_one
  obtain ⟨s,hs⟩ := eventually_atTop.mp hp
  let K := C*ENNReal.ofReal D₀ + 1
  have hk : K ≠ ⊤ := by unfold K; finiteness
  refine ⟨d+K.toReal+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop s,lower_tail_bounds hp] with R hR hS hl
  have hi : ENNReal.ofReal (lowerTail (quotientCost P) R) * energySup d B H₀ D₀ R ≤ K := by
    rw [energySup,ENNReal.mul_iSup]
    refine iSup_le fun f => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hf => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hd => ?_
    apply le_trans (pay_outside (hr.trans hR) (fun x hx => hs _ (hS.trans hx)) f)
    exact (hcost R hR hf).trans (add_le_add (mul_le_mul_of_nonneg_left hd (zero_le _)) le_rfl)
  have hx := ENNReal.toReal_mono hk hi
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.1] at hx
  have hy := ENNReal.toReal_mono (by finiteness) (energy_sup_le d B H₀ D₀ R)
  rw [ENNReal.toReal_natCast] at hy
  rw [energyCeiling,tailScale,← mul_div_assoc,le_div_iff₀ (by linarith [hl.1])]
  linarith

end P23081.V3

