import RadialSymmetry
open MeasureTheory Real Filter Set Topology
open scoped NNReal ContDiff
namespace P23081

noncomputable def diffOne (h : ℝ → ℝ) : Four := fun r _ v _ => (h v - h r)^2
noncomputable def diffTwo (h : ℝ → ℝ) : Four := fun _ s _ w => (h w - h s)^2
noncomputable def localDiff (h : ℝ → ℝ) : Four :=
  fun r _ v _ => if h r = 0 then 0 else (h v - h r)^2

variable {h : ℝ → ℝ} {C : ℝ≥0}
theorem diffInt (K : Kernel) (hl : LipschitzWith C (fun x : R3 => h ‖x‖)) :
    Integrable (speeds (diffOne h)) (collisionMeasure K) ∧
    Integrable (speeds (diffTwo h)) (collisionMeasure K) := by
  have hi : Integrable (fun z => ‖jump z‖^2) (collisionMeasure K) := (boltzmann K).finite
  have hu := hi.const_mul ((C:ℝ)^2)
  have hm := hl.continuous.measurable
  constructor
  · apply hu.mono'
    · exact (((hm.comp (measurable_fst.fst.add jump_meas)).sub
        (hm.comp measurable_fst.fst)).pow_const 2).aestronglyMeasurable
    filter_upwards with z
    have hp := hl.dist_le_mul (z.1.1+jump z) z.1.1
    simp only [dist_eq_norm,Real.norm_eq_abs,add_sub_cancel_left] at hp
    have hh := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,mul_pow] at hh
    simpa [speeds,diffOne,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))] using hh
  · apply hu.mono'
    · exact (((hm.comp (measurable_fst.snd.sub jump_meas)).sub
        (hm.comp measurable_fst.snd)).pow_const 2).aestronglyMeasurable
    filter_upwards with z
    have hp := hl.dist_le_mul (z.1.2-jump z) z.1.2
    simp only [dist_eq_norm,Real.norm_eq_abs,sub_right_comm,sub_self,zero_sub,norm_neg] at hp
    have hh := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,mul_pow] at hh
    simpa [speeds,diffTwo,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))] using hh

theorem localInt (K : Kernel) (hl : LipschitzWith C (fun x : R3 => h ‖x‖)) :
    Integrable (speeds (localDiff h)) (collisionMeasure K) ∧
    Integrable (speeds (fun r s v w => localDiff h v w r s)) (collisionMeasure K) := by
  have hi := (diffInt K hl).1
  have hm := hl.continuous.measurable
  have ha := hm.comp (show Measurable (fun z : Phase => z.1.1) from measurable_fst.fst)
  have hb := hm.comp (measurable_fst.fst.add jump_meas)
  constructor
  · apply hi.mono'
    · exact (Measurable.ite (measurableSet_eq_fun ha measurable_const) measurable_const
        ((hb.sub ha).pow_const 2)).aestronglyMeasurable
    filter_upwards with z
    simp only [speeds,localDiff,diffOne,Real.norm_eq_abs]
    split
    · simp [sq_nonneg]
    · exact le_of_eq (abs_of_nonneg (sq_nonneg _))
  · apply hi.mono'
    · exact (Measurable.ite (measurableSet_eq_fun hb measurable_const) measurable_const
        ((ha.sub hb).pow_const 2)).aestronglyMeasurable
    filter_upwards with z
    simp only [speeds,localDiff,diffOne,Real.norm_eq_abs]
    split
    · simp [sq_nonneg]
    · rw [abs_of_nonneg (sq_nonneg _),sub_sq_comm]

theorem localize (K : Kernel) (hl : LipschitzWith C (fun x : R3 => h ‖x‖)) :
    quadraticForm K (fun x => h ‖x‖) ≤ 2 * ∫ z, speeds (localDiff h) z ∂collisionMeasure K := by
  obtain ⟨h₁,h₂⟩ := diffInt K hl
  obtain ⟨h₃,h₄⟩ := localInt K hl
  have hswap := radialSymmetry K _ _ h₁ h₂ (.inr rfl)
  have hrev := radialSymmetry K _ _ h₃ h₄ (.inl rfl)
  have hp := integral_mono (formInt K hl) ((h₁.add h₂).div_const 2) (by
    intro z
    simp only [inc,Pi.add_apply,speeds,diffOne,diffTwo]
    nlinarith [sq_nonneg (h ‖z.1.1+jump z‖-h ‖z.1.1‖-(h ‖z.1.2-jump z‖-h ‖z.1.2‖))])
  have hq := integral_mono h₁ (h₃.add h₄) (by
    intro z
    simp only [Pi.add_apply,speeds,diffOne,localDiff]
    split <;> split <;> nlinarith [sq_nonneg (h ‖z.1.1+jump z‖-h ‖z.1.1‖)])
  simp only [Pi.add_def] at hp hq
  rw [integral_div,integral_div, integral_add h₁ h₂] at hp
  rw [integral_add h₃ h₄] at hq
  unfold quadraticForm
  rw [integral_div]
  linarith
end P23081
