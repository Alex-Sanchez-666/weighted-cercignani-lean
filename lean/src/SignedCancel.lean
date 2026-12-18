import SignedLog
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ → V}
    {q m L : ℝ} {p : R3 → ℝ} {B : Kernel}

lemma RawLog.split (h : Capped L (tiltM p)) (q : ℝ) :
    RawLog q p = (∫ x, M x * (p x-1) * speed x ^ q) +
      ∫ x, M x * speed x ^ q * phi (p x) := by
  obtain ⟨hi,hj⟩ := signed_int q h
  rw [RawLog,← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with x
  unfold phi; ring

lemma RawLog.cancel (h : Capped L (tiltM p)) (ha : Matches (profiles F) p)
    (hr : represented F (powerW q)) :
    ENNReal.ofReal (RawLog q p) = entropy (logWeight q 0) (tiltM p) := by
  obtain ⟨f,hf⟩ := hr
  have hw : (fun x => speed x^q) ∈ profiles F :=
    ⟨f,fun x hx => (hf _ (norm_pos_iff.mpr hx)).symm⟩
  rw [RawLog.split h,ha _ hw,zero_add,ofReal_integral_eq_lintegral_ofReal (signed_int q h).2
    ((p_bounds h).mono fun x hx => mul_nonneg
      (mul_pos (Mpos _) (Real.rpow_pos_of_pos (speed_pos _) _)).le
        ((sq_nonneg _).trans (phi_sqrt_floor hx.1)))]
  apply lintegral_congr; intro x
  dsimp only [tiltM,logWeight]
  rw [Real.rpow_zero,mul_one,mul_div_cancel_left₀ _ (maxwell_pos x).ne',standard3,
    mul_comm (M x)]
  rfl

lemma RawClass.compensated (hr : represented F (powerW q)) :
    RawClass m L q F B ↔ Controls (boundedRatios m L F) B (logWeight q 0) := by
  constructor
  · rintro ⟨c,hc,hf,hu⟩
    refine ⟨c,hc,hf,?_⟩
    rintro f ⟨p,rfl,hh,hb,ha⟩
    rw [← RawLog.cancel hh ha hr]
    exact hu p hh hb ha
  rintro ⟨c,hc,hf,hu⟩
  refine ⟨c,hc,hf,?_⟩
  intro p hh hb ha
  rw [RawLog.cancel hh ha hr]
  exact hu _ ⟨p,rfl,hh,hb,ha⟩

end P23081.V3

