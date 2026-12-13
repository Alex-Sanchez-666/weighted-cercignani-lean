import MixEnergy
open MeasureTheory Real Set Filter Topology
namespace P23081

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : ℝ → V}
abbrev Tests (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := Coeff × (V →L[ℝ] ℝ)

noncomputable def obs (A : ℝ → V) (u : Tests V) (x : R3) :=
  mode u.1 x + u.2 (A ‖x‖)

theorem shellZero {R : ℝ} (hr : 1 ≤ R) {x : R3} (hx : ‖x‖ < 1) :
    shell plateau R x = 0 := by
  by_contra h
  have hx' : x ∈ ann R := plateauSupport h
  nlinarith [hx'.1,norm_nonneg x]

theorem obsInt (ha : ContinuousOn A (Ioi 0)) {R : ℝ} (hr : 1 ≤ R) (u : Tests V) :
    Integrable (fun x => M x * shell plateau R x * obs A u x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [Metric.ball_mem_nhds (0:R3) zero_lt_one] with y hy
      rw [Metric.mem_ball,dist_zero_right] at hy
      simp [shellZero hr hy]
    have hA : ContinuousAt A ‖x‖ := ha.continuousAt (Ioi_mem_nhds (norm_pos_iff.mpr hx))
    have hm : Continuous M := by unfold M gaussian; fun_prop
    have ho : Continuous (mode u.1) := by unfold mode; fun_prop
    exact (hm.continuousAt.mul (shellSmooth plateauSmooth R).continuous.continuousAt).mul
      (ho.continuousAt.add (u.2.continuous.continuousAt.comp (hA.comp continuousAt_id.norm)))
  · exact ((shellCompact plateauSupport R).mul_left (f := M)).mul_right (f' := obs A u)

noncomputable def shellFunctional (ha : ContinuousOn A (Ioi 0)) {R : ℝ} (hr : 1 ≤ R) :
    Tests V →ₗ[ℝ] ℝ where
  toFun u := ∫ x, M x * shell plateau R x * obs A u x
  map_add' u v := by
    rw [← integral_add (obsInt ha hr u) (obsInt ha hr v)]
    apply integral_congr_ae
    filter_upwards with x
    simp [obs,mode,inner_add_left]
    ring
  map_smul' c u := by
    simp only [RingHom.id_apply,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp [obs,mode,inner_smul_left]
    ring
end P23081
