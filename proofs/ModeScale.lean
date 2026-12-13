import LocalRigidity
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped ContDiff NNReal

theorem scaledResidual (k t : ℝ) (g : R3 → ℝ) (a : Coeff) :
    energy k ((fun x => t*g x) - mode (t • a)) = t^2 * energy k (g-mode a) := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply,mode,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  ring

theorem scaledForm (K : Kernel) (t : ℝ) (g : R3 → ℝ) :
    quadraticForm K (fun x => t*g x) = t^2 * quadraticForm K g := by
  unfold quadraticForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold inc
  ring

theorem modeSum (a b : Coeff) (x : R3) : mode (a+b) x = mode a x + mode b x := by
  simp only [mode,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

theorem modeInf {K : Kernel} {k c : ℝ} (hc : 0 < c)
    (hq : 0 < quadraticForm K g)
    (he : ∀ a, quadraticForm K g < c * energy k (g-mode a)) :
    ∃ a, 0 < energy k (g-mode a) ∧ ∀ b, energy k (g-mode a) ≤ 2*energy k (g-mode b) := by
  let S := range (fun a => energy k (g-mode a))
  have hn : S.Nonempty := range_nonempty _
  have hh : quadraticForm K g / c ∈ lowerBounds S := by
    rintro _ ⟨a,rfl⟩
    exact (div_le_iff₀' hc).mpr (he a).le
  have hp := (div_pos hq hc).trans_le (le_csInf hn hh)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_csInf_lt hn (by linarith : sInf S < 2*sInf S)
  have hi (b : Coeff) := csInf_le (show BddBelow S from ⟨_,hh⟩) (mem_range_self
    (f := fun a => energy k (g-mode a)) b)
  exact ⟨a,hp.trans_le (hi a),fun b => ha.le.trans (mul_le_mul_of_nonneg_left (hi b) (by norm_num))⟩
end P23081
