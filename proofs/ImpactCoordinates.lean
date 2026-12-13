import RelativeBalance
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def impactOut (u ω : R3) := u - (2*inner ℝ u ω) • ω
noncomputable def impactFrame (u : R3) := reflectIso (‖u‖ • sphereDir 0 0 - u)

theorem doubleDirection (a b : ℝ) :
    sphereDir 0 0 - (2*cos a) • sphereDir a b = -sphereDir (2*a) b := by
  ext i
  fin_cases i <;> simp [sphereDir,cos_two_mul,sin_two_mul] <;> ring

theorem frameAxis (u : R3) :
    impactFrame u (‖u‖ • sphereDir 0 0) = u := by
  exact refl_send _ _ (by rw [norm_smul,sphereUnit,mul_one,Real.norm_of_nonneg (norm_nonneg _)])

theorem impactDirection (u : R3) (a b : ℝ) :
    impactOut u (impactFrame u (sphereDir a b)) =
    impactFrame u (‖u‖ • (-sphereDir (2*a) b)) := by
  have he : inner ℝ u (impactFrame u (sphereDir a b)) = ‖u‖*cos a := frameDot _ _ _
  rw [impactOut,he,← doubleDirection,smul_sub,map_sub,frameAxis,smul_smul,map_smul]
  congr 2
  ring

theorem doubleAngleIntegral {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ a in Ioc 0 (π/2), f (2*a)) =
      ENNReal.ofReal (1/2) * ∫⁻ t in Ioc 0 π, f t := by
  have he : (fun a : ℝ => 2*a) ⁻¹' Ioc 0 π = Ioc 0 (π/2) := by
    ext a
    simp only [mem_preimage,mem_Ioc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← he,← setLIntegral_map measurableSet_Ioc hf (measurable_const_mul (2:ℝ)),
    Real.map_volume_mul_left (by norm_num : (2:ℝ) ≠ 0),Measure.restrict_smul,
    lintegral_smul_measure,smul_eq_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),one_div]

theorem impactFactor {a : ℝ} (ha : a ∈ Ioc 0 (π/2)) (u : R3) :
    ENNReal.ofReal (sin a)*ENNReal.ofReal (‖u‖*cos a) =
    ENNReal.ofReal (‖u‖/2)*ENNReal.ofReal (sin (2*a)) := by
  have hn := sin_nonneg_of_nonneg_of_le_pi ha.1.le (by linarith [ha.2,pi_pos])
  rw [← ENNReal.ofReal_mul hn,← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u‖/2),sin_two_mul]
  congr 1
  ring
end P23081
