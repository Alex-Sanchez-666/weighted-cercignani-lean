import Cubic
open MeasureTheory Real Filter Topology
open scoped ContDiff NNReal
namespace P23081
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

noncomputable def Δ (S : Scatter ν) (g : ℝ → ℝ) (z : Ω) :=
  g (S.c z) + g (S.d z) - g (S.a z) - g (S.b z)

noncomputable def Q (S : Scatter ν) (g : ℝ → ℝ) :=
  ∫ z, (Δ S g z)^2/4 ∂ν

theorem scatterDiff (S : Scatter ν) {g : ℝ → ℝ} {L : ℝ≥0} (hl : LipschitzWith L g) (z : Ω) :
    |g (S.c z)-g (S.a z)| ≤ L*S.r z/2 ∧ |g (S.d z)-g (S.b z)| ≤ L*S.r z/2 := by
  have aux (x y : ℝ) (h : |x-y| ≤ S.r z/2) : |g x-g y| ≤ L*S.r z/2 := by
    have hu := hl.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq] at hu
    rw [mul_div_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left h L.coe_nonneg)
  exact ⟨aux _ _ (S.ac z),aux _ _ (S.bd z)⟩

theorem qInt (S : Scatter ν) {g : ℝ → ℝ} {L : ℝ≥0} (hl : LipschitzWith L g) :
    Integrable (fun z => (Δ S g z)^2/4) ν := by
  apply ((S.finite.const_mul ((L:ℝ)^2)).div_const 4).mono'
  · have h := hl.continuous.measurable
    exact (((((h.comp S.mc).add (h.comp S.md)).sub (h.comp S.ma)).sub
      (h.comp S.mb)).pow_const 2).div_const 4 |>.aestronglyMeasurable
  filter_upwards with z
  obtain ⟨h₁,h₂⟩ := scatterDiff S hl z
  have hd : |Δ S g z| ≤ L*S.r z := by
    rw [Δ,show ∀ a b c d : ℝ, c+d-a-b = (c-a)+(d-b) by intros; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,mul_pow] at hh
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (Δ S g z)^2/4)]
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem remainder (S : Scatter ν) {g : ℝ → ℝ} {L : ℝ≥0} (hl : LipschitzWith L g)
    {H e : ℝ} (hh : ∀ x, |g x| ≤ H) (hs : |e| * H ≤ 1/2) :
    |P S g e - e^2*Q S g| ≤ 5*|e|^3*H*(L:ℝ)^2*(∫ z, S.r z ^ 2 ∂ν) := by
  let p := fun x => 1+e*g x
  let f := fun z => diss (p (S.a z)*p (S.b z)) (p (S.c z)*p (S.d z))
  let q := fun z => e^2*((Δ S g z)^2/4)
  let C := 5*|e|^3*H*(L:ℝ)^2
  have hq : Integrable q ν := (qInt S hl).const_mul _
  have hm : Measurable f := by
    have hp : Measurable p := measurable_const.add (measurable_const.mul hl.continuous.measurable)
    have ha := (hp.comp S.ma).mul (hp.comp S.mb)
    have hb := (hp.comp S.mc).mul (hp.comp S.md)
    exact (((hb.sub ha).mul (hb.div ha).log).div_const 4)
  have hc := S.finite.const_mul C
  have hb (z : Ω) : |f z - q z| ≤ C * S.r z ^ 2 := by
    obtain ⟨h₁,h₂⟩ := scatterDiff S hl z
    have hb := cubicPoint (hh _) (hh _) (hh _) (hh _) hs h₁ h₂
    rw [mul_pow,← mul_assoc] at hb
    exact hb
  have hi : Integrable (fun z => f z-q z) ν :=
    hc.mono' (hm.aestronglyMeasurable.sub hq.aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hf : Integrable f ν := by
    change Integrable (f - q) ν at hi
    simpa only [sub_add_cancel] using hi.add hq
  have hu := abs_integral_le_integral_abs.trans (integral_mono hi.abs hc (fun z => hb z))
  rw [integral_sub hf hq,integral_const_mul] at hu
  rw [integral_const_mul] at hu
  exact hu
end P23081
