import TiltIntegral
open MeasureTheory Real Set Filter Topology Asymptotics
open scoped ContDiff
namespace P23081

theorem singleExpansion {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) (hI : 0 < energy 0 h) (t : ℝ) :
    (fun e : ℝ => singleTilt h t e - (1 - (exponent t (energy 0 h):ℂ)*e^2))
      =o[𝓝 0] fun e => e^2 := by
  let z := halfLine t
  have hj : Integrable h maxwellLaw := hs.continuous.integrable_of_hasCompactSupport hc
  have hk : Integrable (fun x => h x ^ 2) maxwellLaw :=
    (hs.continuous.pow 2).integrable_of_hasCompactSupport (by
      apply HasCompactSupport.intro hc
      intro x hx
      have hz : h x = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
      simp [hz])
  have hv : energy 0 h = ∫ x, h x^2 ∂maxwellLaw := by
    rw [maxwellExpectation]; simp [energy]
  have hz : (∫ x, h x ∂maxwellLaw) = 0 := by rw [maxwellExpectation,hm]
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuous hs.continuous
  have ht : Tendsto (fun e : ℝ => |e| * H) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const H
  apply isLittleO_iff.mpr
  intro c hcp
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp ((tiltTaylor z).def (div_pos hcp hI))
  filter_upwards [ht.eventually (gt_mem_nhds hr),perturbClass (by norm_num : (0:ℝ)<1/2)
    (by norm_num) (by norm_num : (1:ℝ)<2) hs hc] with e he hp
  let a := z*(e:ℂ)
  let b := (z*z-z)/2*(e:ℂ)^2
  let f := fun x => 1 + a*(h x:ℂ) + b*↑(h x ^ 2)
  have h₁ : Integrable (fun x => a*(h x:ℂ)) maxwellLaw := (hj.ofReal (𝕜 := ℂ)).const_mul a
  have h₂ : Integrable (fun x => b*(↑(h x ^ 2):ℂ)) maxwellLaw := (hk.ofReal (𝕜 := ℂ)).const_mul b
  have h₃ : Integrable (fun x => 1 + a*(h x:ℂ)) maxwellLaw :=
    (integrable_const _).add h₁
  have h₄ : Integrable f maxwellLaw := h₃.add h₂
  have hf : (∫ x, f x ∂maxwellLaw) = 1 - (exponent t (energy 0 h):ℂ)*e^2 := by
    unfold f
    rw [integral_add h₃ h₂,integral_add (integrable_const _) h₁,integral_const_mul,
      integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,hz,← hv,
      integral_const,measureReal_univ_eq_one,one_smul,← neg_neg (exponent t (energy 0 h):ℂ),← halfCoeff]
    unfold b z
    push_cast
    ring
  rw [← hf,singleTilt,← integral_sub (singleInt hp t) h₄]
  refine (norm_integral_le_of_norm_le (hk.const_mul (c/energy 0 h * e^2)) ?_).trans_eq ?_
  · filter_upwards with x
    have hu : dist (e*h x) 0 < r := by
      rw [Real.dist_eq,sub_zero,abs_mul]
      exact (mul_le_mul_of_nonneg_left (by simpa using hH x) (abs_nonneg e)).trans_lt he
    have hw := hd hu
    have hfx : f x = 1 + z*↑(e*h x) + (z*z-z)/2 * (↑(e*h x):ℂ)^2 := by
      unfold f a b
      push_cast
      ring
    rw [hfx]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow] at hw
    exact hw.trans_eq (by ring)
  · rw [integral_const_mul,← hv,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    field_simp
end P23081
