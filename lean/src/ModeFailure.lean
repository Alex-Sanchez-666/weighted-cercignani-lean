import ModeScale
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped ContDiff NNReal
variable {K : Kernel} {k c : ℝ}

theorem modeFailure (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (hn : ¬ Spectral K k) (hc : 0 < c) :
    ∃ f : R3 → ℝ, ∃ a : Coeff, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      EnergyUnit k (f-mode a) ∧ quadraticForm K f < c ∧
      ∀ b : Coeff, 1/2 ≤ energy k (f-mode b) := by
  unfold Spectral at hn
  push Not at hn
  obtain ⟨g,hg,ht,he⟩ := hn c hc
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ht hg (by simp)
  have hq : 0 < quadraticForm K g := by
    apply lt_of_le_of_ne (formNonneg _ _)
    intro h
    obtain ⟨a,ha⟩ := (regimeNull hk hC).mp h.symm
    have hh := he a
    rw [← h,ha] at hh
    simp [energy] at hh
  obtain ⟨a,ha,hb⟩ := modeInf hc hq he
  let t := (√(energy k (g-mode a)))⁻¹
  have ht' : 0 < t := by unfold t; positivity
  have hi : t^2*energy k (g-mode a) = 1 := by
    unfold t
    rw [inv_pow,sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']
  let f := fun x => t*g x
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hg
  have hu : HasCompactSupport f := ht.mul_left
  refine ⟨f,t • a,hf,hu,⟨hf.continuous.sub (modeCont _),residualInt hf.continuous hu _ _,?_⟩,?_,?_⟩
  · exact ((scaledResidual k t g a).trans hi).le
  · unfold f
    rw [scaledForm]
    have hh : quadraticForm K g < c * energy k (g-mode a) := he a
    calc
      _ < t^2 * (c * energy k (g-mode a)) := mul_lt_mul_of_pos_left hh (by positivity)
      _ = c := by rw [mul_left_comm,hi,mul_one]
  intro b
  obtain ⟨b,rfl⟩ : ∃ b' : Coeff, b = t • b' :=
    ⟨t⁻¹ • b,(smul_inv_smul₀ ht'.ne' b).symm⟩
  unfold f
  rw [scaledResidual]
  linarith [mul_le_mul_of_nonneg_left (hb b) (sq_nonneg t)]
end P23081
