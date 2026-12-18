import SharpThreshold
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {p : R3 → ℝ} {m L : ℝ}

def RawLog (q : ℝ) (p : R3 → ℝ) :=
  ∫ x, M x * speed x ^ q * (p x * log (p x))

def RawClass {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m L q : ℝ) (F : ℝ → V) (B : Kernel) :=
  ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ p : R3 → ℝ, Capped L (tiltM p) →
    (∀ᵐ x, m ≤ p x) → Matches (profiles F) p →
    c * ENNReal.ofReal (RawLog q p) ≤ diss B (tiltM p)

lemma p_meas (h : Capped L (tiltM p)) : Measurable p := by
  have hh : p = fun x => tiltM p x / maxwell x := by
    funext x; rw [tiltM,mul_div_cancel_left₀ _ (maxwell_pos _).ne']
  rw [hh]; exact h.meas.div maxwell_cont.measurable

lemma p_bounds (h : Capped L (tiltM p)) : ∀ᵐ x, p x ∈ Icc 0 L := by
  filter_upwards [h.top] with x hx
  have he := h.pos x
  rw [tiltM] at hx he
  rw [mul_comm L] at hx
  exact ⟨nonneg_of_mul_nonneg_right he (maxwell_pos x),
    le_of_mul_le_mul_left hx (maxwell_pos _)⟩

lemma signed_int (q : ℝ) (h : Capped L (tiltM p)) :
    Integrable (fun x => M x * (p x - 1) * speed x ^ q) ∧
    Integrable (fun x => M x * speed x ^ q * phi (p x)) := by
  have hm := p_meas h
  constructor
  · apply ((weightInt q).mul_const (L+1)).mono' (by unfold speed M gaussian; fun_prop)
    filter_upwards [p_bounds h] with x hx
    rw [Real.norm_eq_abs,mul_right_comm,abs_mul,
      abs_of_pos (mul_pos (Mpos _) (Real.rpow_pos_of_pos (speed_pos _) _))]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1,hx.2],by linarith [hx.2]⟩)
      (mul_pos (Mpos _) (Real.rpow_pos_of_pos (speed_pos _) _)).le
  apply ((weightInt q).mul_const ((L+1)^2)).mono' (by unfold speed M gaussian phi; fun_prop)
  filter_upwards [p_bounds h] with x hx
  have hn := (sq_nonneg _).trans (phi_sqrt_floor hx.1)
  have ht := mul_pos (Mpos x) (Real.rpow_pos_of_pos (speed_pos x) q)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.le hn)]
  exact mul_le_mul_of_nonneg_left ((phi_below hx.1).trans
    (sq_le_sq' (by linarith [hx.1,hx.2]) (by linarith [hx.2]))) ht.le

end P23081.V3

