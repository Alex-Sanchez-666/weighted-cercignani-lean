import AngularGrowth
open MeasureTheory Real Set Filter Topology
open scoped NNReal
namespace P23081

noncomputable def blade (ψ : ℝ → ℝ) (R r : ℝ) := ψ (r^2-R^2)
noncomputable def anglePart (K : Kernel) (ψ : ℝ → ℝ) (R : ℝ) (x y : R3) :=
  ∫ a, radialTerm K (localDiff (blade ψ R)) ((x,y),a) ∂angles

theorem radialTermPos (K : Kernel) (h : ℝ → ℝ) (z : Phase) :
    0 ≤ radialTerm K (localDiff h) z := by
  unfold radialTerm localDiff
  apply mul_nonneg (weight_nonneg _ _)
  split <;> positivity

theorem combinePowers (x y : R3) (γ ν : ℝ) :
    ‖x-y‖^γ * (speed y*‖x-y‖)^ν ≤ speed y^ν * ‖x-y‖^(γ+ν) := by
  rw [mul_rpow (speed_pos y).le (norm_nonneg _),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (speed_pos y).le _)
  by_cases hz : γ+ν = 0
  · rw [hz,rpow_zero]
    rcases (norm_nonneg (x-y)).eq_or_lt with h|h
    · rw [← h]
      by_cases hg : γ = 0
      · have hn : ν = 0 := by linarith
        simp [hg,hn]
      rw [zero_rpow hg,zero_mul]; norm_num
    · rw [← rpow_add h,hz,rpow_zero]
  rw [rpow_add' (norm_nonneg _) hz]

theorem angularShell {K : Kernel} {ν : ℝ} (ha : AngularGrowth K ν)
    {ψ : ℝ → ℝ} {L : ℝ≥0} (hl : LipschitzWith L ψ)
    {H : ℝ} (hh : ∀ r, |ψ r| ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, ∀ x y : R3,
      anglePart K ψ R x y ≤
        C * M x * (M y * speed y^ν * ‖x-y‖^(K.γ+ν)) := by
  obtain ⟨B,hb,hcap⟩ := ha
  let F := 4*(L:ℝ)^2+4*H^2
  have hf : 0 ≤ F := by unfold F; positivity
  refine ⟨(1+F)*2*π*B, by positivity,?_⟩
  intro R x y
  let d := speed y*‖x-y‖
  have hd : 0 ≤ d := mul_nonneg (speed_pos _).le (norm_nonneg _)
  let W := M x*M y*‖x-y‖^K.γ
  have hw : 0 ≤ W := mul_nonneg (mul_pos (Mpos x) (Mpos y)).le (rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hi,hu⟩ := hcap d hd
  have hj : Integrable (fun a : ℝ × ℝ => angularCap K d a.1) angles :=
    hi.comp_fst (volume.restrict (Ioc 0 (2*π)))
  have he : anglePart K ψ R x y ≤ ∫ a, (W*F)*angularCap K d a.1 ∂angles := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => radialTermPos _ _ _))
      (hj.const_mul (W*F))
    have ht : ∀ᵐ a ∂angles, a.1 ∈ Ioc (0:ℝ) (π/2) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with a ht'
    have h := shellBound hl hh R x y (shift (x-y) a.1 a.2) (elastic_energy _ _ _ _)
      ht'.1.le (shift_bound _ _ _)
    change W * |folded K.b a.1| *
      (if shell ψ R x = 0 then 0 else (shell ψ R (x+shift (x-y) a.1 a.2)-shell ψ R x)^2) ≤ _
    have hs : (if shell ψ R x = 0 then 0 else (shell ψ R (x+shift (x-y) a.1 a.2)-shell ψ R x)^2)
        ≤ F * min 1 ((d*a.1)^2) := by
      split
      · positivity
      · exact h
    apply (mul_le_mul_of_nonneg_left hs (mul_nonneg hw (abs_nonneg _))).trans
    unfold angularCap
    exact le_of_eq (by ring)
  unfold angles at he
  rw [integral_const_mul,integral_fun_fst (angularCap K d),smul_eq_mul,
    Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (by positivity)] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity : (0:ℝ) ≤ 2*π)) (mul_nonneg hw hf)).trans
  have hm := Mpos x
  have hn := Mpos y
  have hp := speed_pos y
  have hq := mul_le_mul_of_nonneg_left (combinePowers x y K.γ ν)
    (by positivity : 0 ≤ F*2*π*B*M x*M y)
  unfold W d
  linarith [show 0 ≤ 2*π*B*M x*M y*speed y^ν*‖x-y‖^(K.γ+ν) by positivity]
end P23081
