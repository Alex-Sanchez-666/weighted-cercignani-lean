import LogSlope
open MeasureTheory Real Set Filter Topology
open scoped ContDiff NNReal
namespace P23081

theorem secant {m L a b : ℝ} (hm : 0 < m) (ha : a ∈ Icc m L) (hb : b ∈ Icc m L) :
    ∃ c ∈ Icc m L, b-a = c*(log b-log a) := by
  have hp := hm.trans_le ha.1
  have hq := hm.trans_le hb.1
  rcases le_total a b with h|h
  · obtain ⟨c,hc,he⟩ := logSlope hp h
    rw [log_div hq.ne' hp.ne'] at he
    refine ⟨c,⟨ha.1.trans hc.1,hc.2.trans hb.2⟩,?_⟩
    rw [he,mul_div_cancel₀ _ (hp.trans_le hc.1).ne']
  obtain ⟨c,hc,he⟩ := logSlope hq h
  rw [log_div hp.ne' hq.ne'] at he
  refine ⟨c,⟨hb.1.trans hc.1,hc.2.trans ha.2⟩,?_⟩
  have hs := (eq_div_iff (hq.trans_le hc.1).ne').mp he
  linarith

noncomputable def Phi (t : ℝ) := t*log t-t+1
noncomputable def E (q : ℝ) (p : R3 → ℝ) :=
  ∫ x : R3, M x * speed x ^ q * Phi (p x)
noncomputable def energy (q : ℝ) (h : R3 → ℝ) :=
  ∫ x : R3, M x * speed x ^ q * h x ^ 2
noncomputable def inc (g : R3 → ℝ) (z : Phase) :=
  g (z.1.1+jump z)+g (z.1.2-jump z)-g z.1.1-g z.1.2
noncomputable def quadraticForm (K : Kernel) (g : R3 → ℝ) :=
  ∫ z, inc g z ^ 2 / 4 ∂collisionMeasure K
noncomputable def integrand (p : R3 → ℝ) (z : Phase) :=
  diss (p z.1.1 * p z.1.2) (p (z.1.1+jump z) * p (z.1.2-jump z))

theorem dissipation (K : Kernel) (p : R3 → ℝ) :
    D K (fun x => M x * p x) = ∫ z, integrand p z ∂collisionMeasure K := by
  unfold D collisionMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (integrand p)]
  apply integral_congr_ae
  filter_upwards [ae_angle] with z hz
  have he : M (z.1.1+jump z) * M (z.1.2-jump z) = M z.1.1*M z.1.2 := balance _ _ _ _
  rw [ENNReal.toReal_ofReal (weight_nonneg K z),smul_eq_mul,weight,
    abs_of_nonneg (folded_pos K hz),integrand]
  rw [mul_mul_mul_comm (M z.1.1) (p z.1.1),
    mul_mul_mul_comm (M (z.1.1+jump z)) (p (z.1.1+jump z)),he,
    diss_scale (mul_pos (Mpos _) (Mpos _)).ne']
  ring

theorem dissSandwich {m L : ℝ} {p : R3 → ℝ} (hm : 0 < m) (hp : ∀ x, p x ∈ Icc m L)
    (z : Phase) :
    m^2 * (inc (log ∘ p) z ^ 2/4) ≤ integrand p z ∧
    integrand p z ≤ L^2 * (inc (log ∘ p) z ^ 2/4) := by
  have h (x y : R3) : p x * p y ∈ Icc (m^2) (L^2) := by
    rw [sq,sq]
    exact ⟨mul_le_mul (hp x).1 (hp y).1 hm.le (hm.le.trans (hp x).1),
      mul_le_mul (hp x).2 (hp y).2 (hm.le.trans (hp y).1) (hm.le.trans ((hp x).1.trans (hp x).2))⟩
  have hn (x : R3) := (hm.trans_le (hp x).1).ne'
  obtain ⟨c,hc,he⟩ := secant (sq_pos_of_pos hm) (h z.1.1 z.1.2) (h (z.1.1+jump z) (z.1.2-jump z))
  have eq : integrand p z = c * (inc (log ∘ p) z ^ 2/4) := by
    unfold integrand diss
    rw [he,log_div (mul_ne_zero (hn _) (hn _)) (mul_ne_zero (hn _) (hn _)),
      log_mul (hn _) (hn _),log_mul (hn _) (hn _)]
    simp only [inc,Function.comp_apply]
    ring
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_right hc.1 (by positivity),mul_le_mul_of_nonneg_right hc.2 (by positivity)⟩

theorem formInt (K : Kernel) {g : R3 → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g) :
    Integrable (fun z => inc g z ^ 2 / 4) (collisionMeasure K) := by
  apply ((boltzmann K).finite.const_mul ((C:ℝ)^2)).mono'
  · have hm := hg.continuous.measurable
    have hj := jump_meas
    unfold inc
    fun_prop
  filter_upwards with z
  have h₁ := hg.dist_le_mul (z.1.1 + jump z) z.1.1
  have h₂ := hg.dist_le_mul (z.1.2 - jump z) z.1.2
  simp only [Real.norm_eq_abs,dist_eq_norm,add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,norm_neg] at h₁ h₂
  have h : |inc g z| ≤ 2*C*‖jump z‖ := by
    unfold inc
    rw [show ∀ a b c d : ℝ, c+d-a-b = (c-a)+(d-b) by intros; ring]
    apply (abs_add_le _ _).trans
    linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,mul_pow] at hh
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (inc g z)^2/4)]
  change _ ≤ (C:ℝ)^2 * ‖jump z‖^2
  linarith

structure RatioClass (m L : ℝ) (p : R3 → ℝ) : Prop where
  lower : 0 < m
  low : m < 1
  high : 1 < L
  bounds : ∀ x, p x ∈ Icc m L
  smooth : ContDiff ℝ ∞ p
  compact : HasCompactSupport (fun x => p x - 1)

variable {m L : ℝ} {p : R3 → ℝ}
theorem RatioClass.logSmooth (h : RatioClass m L p) : ContDiff ℝ ∞ (log ∘ p) :=
  h.smooth.log (fun x => (h.lower.trans_le (h.bounds x).1).ne')

theorem RatioClass.logCompact (h : RatioClass m L p) : HasCompactSupport (log ∘ p) := by
  apply HasCompactSupport.intro h.compact
  intro x hx
  have he : p x = 1 := sub_eq_zero.mp (not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn)))
  simp [he]

theorem nonlinearComparison (K : Kernel) (h : RatioClass m L p) :
    m^2 * quadraticForm K (log ∘ p) ≤ D K (fun x => M x*p x) ∧
    D K (fun x => M x*p x) ≤ L^2 * quadraticForm K (log ∘ p) := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.logCompact h.logSmooth (by simp)
  have hi := formInt K hC
  have hd := dissSandwich h.lower h.bounds
  have hj : Integrable (integrand p) (collisionMeasure K) := by
    apply (hi.const_mul (L^2)).mono'
    · have hm := h.smooth.continuous.measurable
      have ht := jump_meas
      unfold integrand diss
      fun_prop
    filter_upwards with z
    have hn : 0 ≤ integrand p z := le_trans (by positivity) (hd z).1
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact (hd z).2
  rw [dissipation,quadraticForm,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hi.const_mul _) hj (fun z => (hd z).1),
    integral_mono hj (hi.const_mul _) (fun z => (hd z).2)⟩
end P23081
