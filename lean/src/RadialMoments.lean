import SignedClassification
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {p : R3 → ℝ} {m L q γ ν j : ℝ} {b : ℝ → ℝ}

/-- A finite list, bounded at zero and with at most polynomial growth. -/
def MomentProfiles (F : ℝ → V) : Prop :=
  AnalyticOnNhd ℝ F (Ioi 0) ∧
  ∃ C k : ℝ, ∀ r > 0, ‖F r‖ ≤ C * (1+r)^k

def changeField (F : ℝ → V) (p : R3 → ℝ) (x : R3) :=
  (tiltM p x - maxwell x) • F ‖x‖

lemma change_field_int (ha : MomentProfiles F) (h : Capped L (tiltM p)) :
    Integrable (changeField F p) := by
  obtain ⟨hc,C,k,hb⟩ := ha
  have hv : ∀ᵐ x : R3, x ∈ ({0} : Set R3)ᶜ := by simp [ae_iff]
  have ht : ContinuousOn (fun x : R3 => F ‖x‖) ({0} : Set R3)ᶜ :=
    hc.continuousOn.comp continuous_norm.continuousOn
      (fun x hx => norm_pos_iff.mpr hx)
  have hm := ht.aestronglyMeasurable (μ:=volume) (measurableSet_singleton 0).compl
  rw [Measure.restrict_eq_self_of_ae_mem hv] at hm
  have hi := ((signed_int k h).1.norm.mul_const C)
  apply hi.mono' ((h.meas.sub maxwell_cont.measurable).aestronglyMeasurable.smul hm)
  filter_upwards [hv] with x hx
  have hd : tiltM p x - maxwell x = M x*(p x - 1) := by
    rw [tiltM,standard3]; ring
  change ‖(tiltM p x - maxwell x) • F ‖x‖‖ ≤ ‖M x * (p x-1) * speed x ^ k‖ * C
  rw [norm_smul,hd,norm_mul _ (speed x ^ k),Real.norm_eq_abs (speed x ^ k),
    abs_of_pos (Real.rpow_pos_of_pos (speed_pos _) _),mul_assoc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (hb _ (norm_pos_iff.mpr hx)) (norm_nonneg _)

omit [FiniteDimensional ℝ V] in
lemma dual_change [CompleteSpace V] (hi : Integrable (changeField F p))
    (u : V →L[ℝ] ℝ) {a : R3 → ℝ} (ha : ∀ x : R3, x ≠ 0 → a x = u (F ‖x‖)) :
    (∫ x, M x*(p x-1)*a x) = u (∫ x, changeField F p x) := by
  rw [← u.integral_comp_comm hi]
  refine integral_congr_ae ?_
  have hv : ∀ᵐ x : R3, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hv] with x hx
  rw [ha x hx,changeField,map_smul,smul_eq_mul,tiltM,standard3]
  ring

lemma moment_convention (hi : Integrable (changeField F p)) :
    Matches (profiles F) p ↔ (∫ x, changeField F p x) = 0 := by
  letI := FiniteDimensional.complete ℝ V
  constructor
  · intro hm
    by_contra hn
    obtain ⟨u,hu⟩ := SeparatingDual.exists_eq_one (R:=ℝ) hn
    have he := hm (fun x => u (F ‖x‖)) ⟨u,fun _ _ => rfl⟩
    rw [dual_change hi u (fun _ _ => rfl),hu] at he
    exact one_ne_zero he
  rintro he a ⟨u,ha⟩
  rw [dual_change hi u ha,he,map_zero]

end P23081.V3

