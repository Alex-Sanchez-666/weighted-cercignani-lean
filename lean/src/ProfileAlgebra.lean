import WpRate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P Q : ℝ → ℝ}

lemma power_profile (q : ℝ) : Profile (power q) := by
  refine ⟨by unfold power; fun_prop,?_,2^|q|,Real.one_le_rpow (by norm_num) (abs_nonneg _),?_⟩
  · intro x hx; exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  exact fun x y hx hy h₁ h₂ => power_close q hx hy h₁ h₂

lemma log_rate_profile : Profile logRate := by
  refine ⟨by unfold logRate; fun_prop,fun x hx =>
    add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hx),2,by norm_num,?_⟩
  intro x y hx hy h₁ h₂
  have hh := Real.log_le_log (zero_lt_one.trans_le hx) h₁
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hy).ne'] at hh
  unfold logRate
  linarith [log_nonneg hy,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma Profile.sum (hp : Profile P) (hq : Profile Q) : Profile (fun x => P x + Q x) := by
  obtain ⟨C,hC,h⟩ := hp.comp
  obtain ⟨D,hD,k⟩ := hq.comp
  refine ⟨hp.meas.add hq.meas,fun x hx => add_pos (hp.pos _ hx) (hq.pos _ hx),
    C+D,by linarith,?_⟩
  intro x y hx hy h₁ h₂
  rw [mul_add]
  exact add_le_add ((h _ _ hx hy h₁ h₂).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (zero_le_one.trans hD)) (hp.pos _ hy).le))
    ((k _ _ hx hy h₁ h₂).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (zero_le_one.trans hC)) (hq.pos _ hy).le))

lemma Profile.ramp (hp : Profile P) (q : ℝ) : Profile (V3.ramp q P) := by
  have hq := power_profile q
  obtain ⟨C,hC,h⟩ := hp.comp
  obtain ⟨D,hD,k⟩ := hq.comp
  refine ⟨hq.meas.mul hp.meas,fun x hx => mul_pos (hq.pos _ hx) (hp.pos _ hx),
    D*C,one_le_mul_of_one_le_of_one_le hD hC,?_⟩
  intro x y hx hy h₁ h₂
  rw [V3.ramp,V3.ramp,mul_mul_mul_comm D]
  exact mul_le_mul (k _ _ hx hy h₁ h₂) (h _ _ hx hy h₁ h₂) (hp.pos _ hx).le
    (mul_nonneg (zero_le_one.trans hD) (hq.pos _ hy).le)

lemma ray_powers (p q : ℝ) : RayCmp (ramp p (power q)) (power (p+q)) := by
  apply RayCmp.same; intro r hr
  exact (Real.rpow_add (zero_lt_one.trans_le hr) p q).symm

lemma ray_max (q : ℝ) : RayCmp (fun r : ℝ => 1+r^q) (power (max 0 q)) := by
  have he (r : ℝ) (hr : 1 ≤ r) : 1 ≤ r^(max 0 q) ∧ r^q ≤ r^(max 0 q) :=
    ⟨Real.one_le_rpow hr (le_max_left _ _),
      Real.rpow_le_rpow_of_exponent_le hr (le_max_right _ _)⟩
  constructor
  · refine ⟨2,by norm_num,?_⟩
    intro r hr; unfold power; linarith [(he r hr).1,(he r hr).2]
  refine ⟨1,zero_lt_one,?_⟩
  intro r hr
  rw [one_mul,power]
  rcases le_total 0 q with h|h
  · rw [max_eq_right h]; linarith
  rw [max_eq_left h,Real.rpow_zero]
  exact le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hr) _)

end P23081.V3

