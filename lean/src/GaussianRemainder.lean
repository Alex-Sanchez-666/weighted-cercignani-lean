import CenterAbsorb
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def offBall (R : ℝ) (g : Vel d → ℝ≥0∞) := ∫⁻ v, tailFn R g v
lemma offBall_antitone (g : Vel d → ℝ≥0∞) : Antitone (fun R => offBall R g) := by
  intro r s h
  simp only [offBall,tailFn,lintegral_indicator (tailMeasSet _)]
  exact lintegral_mono_set (fun _ hv => lt_of_le_of_lt h hv)

theorem offBall_decay {g : Vel d → ℝ≥0∞} (hg : Measurable g) (hi : (∫⁻ v, g v) ≠ ⊤) :
    Tendsto (fun R => offBall R g) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => offBall n g) atTop (𝓝 0) := by
    have he : (∫⁻ _ : Vel d, (0:ℝ≥0∞)) = 0 := by simp
    rw [← he]
    apply tendsto_lintegral_of_dominated_convergence (F:=fun n => tailFn n g)
      g (fun n => tailFn_meas _ hg) _ hi
    · refine Eventually.of_forall fun v => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖v‖)] with n hn
      simp [tailFn,not_lt.mpr hn]
    · intro n
      exact Eventually.of_forall fun v => indicator_le_self _ _ v
  rw [ENNReal.tendsto_nhds_zero] at ht ⊢
  intro ε hε
  obtain ⟨n,hn⟩ := (ht ε hε).exists
  filter_upwards [eventually_ge_atTop (n:ℝ)] with r hr
  exact (offBall_antitone g hr).trans hn

variable {P : ℝ → ℝ}

theorem Profile.growth (h : Profile P) :
    ∃ N : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 1 ≤ x → P x ≤ A*x^N := by
  obtain ⟨N,hn⟩ := h.polynomial
  have hp := h.pos 1 le_rfl
  refine ⟨N,2^N*P 1,by positivity,?_⟩
  intro x hx
  have hh := hn x 1 hx le_rfl
  rw [div_one,max_eq_left ((div_le_self zero_le_one hx).trans hx),mul_pow,mul_right_comm] at hh
  exact hh

def envelope (P : ℝ → ℝ) (v : Vel d) := wt P ‖v‖ * (ENNReal.ofReal (‖v‖^2) * mm v)
@[fun_prop] lemma envelope_meas (h : Profile P) : Measurable (envelope (d:=d) P) := by
  have := h.wt_meas; unfold envelope; fun_prop

lemma M_power [NeZero d] (n : ℕ) : Integrable (fun v : Vel d => ‖v‖^n * maxwell v) := by
  have hp : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  simpa only [Real.rpow_natCast] using M_moment (d:=d)
    (p:=(n:ℝ)) (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)

theorem Profile.envelope_decay [NeZero d] (h : Profile P) :
    Tendsto (fun R => offBall R (envelope (d:=d) P)) atTop (𝓝 0) := by
  obtain ⟨n,A,hA,hu⟩ := h.growth
  let f : Vel d → ℝ := fun v => A * (‖v‖^(n+2) * maxwell v)
  have hf : Integrable f := (M_power _).const_mul _
  have hn (v : Vel d) : 0 ≤ f v := mul_nonneg hA.le (mul_nonneg (by positivity) (maxwell_pos v).le)
  have hi : (∫⁻ v, ENNReal.ofReal (f v)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  have ht := offBall_decay (by unfold f; fun_prop) hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  apply lintegral_mono; intro v
  by_cases hv : v ∈ {x : Vel d | R < ‖x‖}
  swap
  · simp only [tailFn,indicator_of_notMem hv,le_refl]
  simp only [tailFn,indicator_of_mem hv]
  have hx := hR.trans (le_of_lt (show R < ‖v‖ from hv))
  simp only [f,pow_add,envelope,wt,max_eq_right hx,mm]
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (h.pos _ hx).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (hu _ hx)
    (mul_nonneg (sq_nonneg _) (maxwell_pos v).le)).trans ?_
  exact le_of_eq (by ring)

end P23081.V3

