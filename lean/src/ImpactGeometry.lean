import PathProduction
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem arc_range (k σ : Dir d) : arc (k,σ) ∈ Icc 0 π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

theorem dir_dist (k σ : Dir d) :
    ‖k.val - σ.val‖ = 2 * sin (arc (k,σ)/2) := by
  have ht := arc_range k σ
  have he := sin_sq_eq_half_sub (arc (k,σ)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_arc] at he
  have hp := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ arc (k,σ)/2 by linarith [ht.1])
    (show arc (k,σ)/2 ≤ π by linarith [ht.2,pi_pos])
  have hs : ‖k.val - σ.val‖^2 = (2*sin (arc (k,σ)/2))^2 := by
    rw [norm_sub_sq_real,unit_dir,unit_dir]
    simp only [chord] at he
    nlinarith
  nlinarith [norm_nonneg (k.val-σ.val)]

theorem dir_sum (k σ : Dir d) :
    ‖k.val + σ.val‖ = 2 * cos (arc (k,σ)/2) := by
  have ht := arc_range k σ
  have he := cos_two_mul (arc (k,σ)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_arc] at he
  have hp : 0 ≤ cos (arc (k,σ)/2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_pos], by linarith [ht.2]⟩
  have hs : ‖k.val + σ.val‖^2 = (2*cos (arc (k,σ)/2))^2 := by
    rw [norm_add_sq_real,unit_dir,unit_dir]
    simp only [chord] at he
    nlinarith
  nlinarith [norm_nonneg (k.val+σ.val)]

theorem impact_cos (v : Vel d) {r : ℝ} (hr : 0 ≤ r) (k σ : Dir d) :
    ‖(state v r σ).1 - (state v r k).2‖ = r * cos (arc (k,σ)/2) := by
  have he : (state v r σ).1 - (state v r k).2 = (r/2) • (k.val+σ.val) := by
    dsimp [state,assemble]; module
  rw [he,norm_smul,dir_sum,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ r/2)]
  ring

theorem impact_sin (v : Vel d) {r : ℝ} (hr : 0 ≤ r) (k σ : Dir d) :
    ‖(state v r σ).2 - (state v r k).2‖ = r * sin (arc (k,σ)/2) := by
  have he : (state v r σ).2 - (state v r k).2 = (r/2) • (k.val-σ.val) := by
    dsimp [state,assemble]; module
  rw [he,norm_smul,dir_dist,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ r/2)]
  ring

theorem half_cos {θ : ℝ} (ht : θ ∈ Icc 0 (π/2)) : 1/2 ≤ cos (θ/2) := by
  obtain ⟨hl,hu⟩ := ht
  have hp : 0 ≤ cos (θ/2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have he := cos_two_mul (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  nlinarith [cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hu⟩)]

theorem half_sin {θ : ℝ} (ht : θ ∈ Icc 0 π) : θ/π ≤ sin (θ/2) := by
  simpa using Real.mul_le_sin (x:=θ/2) (by linarith [ht.1]) (by linarith [ht.2])

end P23081.V3

