import FirstVariationWitness
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {q m L γ : ℝ} {b : ℝ → ℝ}

theorem RawClass.representation (a : Angular 3 b) (hg : -(3:ℝ) < γ)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (hA : AnalyticOnNhd ℝ F (Ioi 0))
    (mass : represented F (fun _ => 1)) (kin : represented F (fun r => r^2))
    (h : RawClass m L q F (product γ b)) : represented F (powerW q) := by
  by_contra hn
  obtain ⟨g,hs,ht,hv,hf,hw,hr⟩ := raw_witness hA mass kin hn
  obtain ⟨C,hc,hb⟩ := a.smooth_upper (γ:=γ) (by simpa using hg) hs ht
  obtain ⟨c,hp,hu,he⟩ := h
  have h₀ := ENNReal.toReal_pos hp.ne' hu
  have h₁ := perturbClass hm hm' hl hs ht
  have h₂ := perturbClass (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num : (1:ℝ)<2) hs ht
  have h₃ : ∀ᶠ t in 𝓝 (0:ℝ), C*t < c.toReal :=
    (show Tendsto (fun t => C*t) (𝓝 0) (𝓝 0) from
      by simpa using (continuousAt_id (x:=(0:ℝ))).tendsto.const_mul C).eventually (gt_mem_nhds h₀)
  obtain ⟨t,⟨h₄,h₅,h₆⟩,hx⟩ := (((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  let p := P23081.perturb g t
  have ha : Matches (profiles F) p := by
    intro u hu
    unfold p
    rw [scaledMoment,hf _ hu,mul_zero]
  have hy : tiltM p ∈ radialTests m L F := by
    refine ⟨p,rfl,h₄,?_,ha,?_⟩
    · intro b
      change (∫ x, M x * (P23081.perturb g t x - 1) * mode b x) = 0
      rw [scaledMoment,hv _ ⟨b,rfl⟩,mul_zero]
    intro x y he'
    simp only [p,P23081.perturb,hr x y he']
  have hz : Capped L (tiltM p) := by
    obtain ⟨_,_,hy',_⟩ := tests_in_ratios hy
    exact hy'
  have hi : t ≤ RawLog q p := by
    rw [RawLog.split hz]
    unfold p
    rw [scaledMoment g (fun x => speed x^q),hw,mul_one]
    apply le_add_of_nonneg_right
    apply integral_nonneg_of_ae
    filter_upwards [p_bounds hz] with x hq
    exact mul_nonneg (mul_pos (Mpos x) (Real.rpow_pos_of_pos (speed_pos x) _)).le
      ((sq_nonneg _).trans (phi_sqrt_floor hq.1))
  have hh := (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hi) (zero_le c)).trans
    ((he p hz (Eventually.of_forall fun x => (h₄.bounds x).1) ha).trans (hb t h₅.bounds))
  rw [← ENNReal.ofReal_toReal hu,← ENNReal.ofReal_mul h₀.le] at hh
  have ho := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*t^2)).mp hh
  linarith [mul_lt_mul_of_pos_right h₆ hx]

end P23081.V3

