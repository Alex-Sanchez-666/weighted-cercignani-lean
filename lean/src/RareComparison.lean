import TrialMoment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a η δ ρ A B : ℝ} {P : ℝ → ℝ}

lemma rare_vanish (hr : 0 < ρ) (he : 0 < η) :
    Tendsto (rare ρ η) atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using stretch_limit hr he 0

lemma rare_pos (ρ η R : ℝ) : 0 < rare ρ η R := exp_pos _

lemma Room.shell (h : Room a η ρ δ B A) (hu : η ≤ 2) :
    ∃ q : ℝ, q < 1/2 ∧ ∀ᶠ R : ℝ in atTop, exp (-q*R^2) ≤ rare ρ η R := by
  rcases hu.eq_or_lt with hη|hη
  · refine ⟨ρ,h.cap hη,?_⟩
    filter_upwards with R
    simp [rare,hη]
  refine ⟨1/4,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr hη)).eventually
    (eventually_ge_atTop (4*ρ))] with R hr hx
  have he : R^(2-η) * R^η = R^2 := by
    rw [← Real.rpow_add hr,sub_add_cancel,Real.rpow_two]
  rw [rare,Real.exp_le_exp]
  linarith only [he,mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hr.le η)]

lemma Profile.rare_le (hp : Profile P) (hr : 0 < ρ) (he : 0 < η) :
    ∀ᶠ R in atTop, rare ρ η R ≤ P R := by
  obtain ⟨N,hN⟩ := hp.polynomial
  have ht := hp.pos 1 le_rfl
  have hx : Tendsto (fun R : ℝ => (2*R)^N * rare ρ η R) atTop (𝓝 0) := by
    simpa only [rare,mul_pow,mul_assoc,mul_zero] using
      (tendsto_const_nhds (x:=(2:ℝ)^N)).mul (stretch_limit hr he N)
  filter_upwards [hx.eventually (gt_mem_nhds ht),eventually_ge_atTop (1:ℝ)] with R hu hR
  have hj := zero_lt_one.trans_le hR
  have hh : 1/R ≤ R := by rw [div_le_iff₀ hj]; nlinarith
  have hi := hN 1 R le_rfl hR
  rw [div_one,max_eq_right hh] at hi
  exact le_of_mul_le_mul_left (hu.le.trans hi) (by positivity)

end P23081.V3

