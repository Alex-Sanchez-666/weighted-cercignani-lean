import EmpiricalMoment
open MeasureTheory Real Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ K : ℝ} {f : GasField} {P : Measure Cloud}
    {p : GasTuple 2 → ℝ} {q : GasState → ℝ} {a : R3 → ℝ}

noncomputable def empiricalVelocity (d : ℝ) (a : R3 → ℝ) (z : Cloud) :=
  d^2 * (∑ i, a (z.2.2 i)) - ∫ v, a v*M v

theorem boundedTestInt {X : Type*} [MeasureSpace X] {u b : X → ℝ} (hi : Integrable u)
    (hm : Measurable b) (hb : ∀ x, |b x| ≤ K) : Integrable (fun x => u x*b x) := by
  refine (hi.abs.mul_const K).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

theorem CloudWindow.velocitySignal (hw : CloudWindow h T e A B f) (ht : t ∈ Set.Icc 0 T)
    (ha : Measurable a) (hb : ∀ v, |a v| ≤ K) :
    signal (f t) t a = (∫ z, gasSection f t z*a z.2) - ∫ v, a v*M v := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  obtain ⟨hi,he⟩ := shearProduct maxwellInt (boundedTestInt maxwellInt ha hb) hm (hm.mul ha) t
  rw [maxwellMass,one_mul] at he
  have hj := boundedTestInt (hw.sectionInt ht) (ha.comp measurable_snd) (fun z => hb z.2)
  have hh (z : GasState) : a z.2 * (f t z.1 z.2 - freeCloud t z.1 z.2) =
      gasSection f t z*a z.2 - M (z.1-t • z.2)*(M z.2*a z.2) := by
    unfold gasSection freeCloud
    ring
  unfold signal
  simp_rw [hh]
  simp only [Function.comp_apply] at hj
  rw [integral_sub hj hi,he]
  simp_rw [mul_comm (a _) (M _)]

theorem CloudWindow.empiricalMSE [IsProbabilityMeasure P]
    (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Set.Icc 0 T) (hd : d ∈ Set.Ioc 0 1) (hq : θ ∈ Set.Ioc 0 1)
    (h₁ : FirstIntensity d P q) (hi : Integrable q)
    (ho : OrderedDensity P d p) (hm : Measurable p)
    (hc : (∫ z, |q z-gasSection f t z|) + (∫ x, |p x-restrictedProduct f t d x|) ≤ 2*d^θ)
    (ha : Measurable a) (hb : ∀ v, |a v| ≤ K) :
    (∫ z, |empiricalVelocity d a z - signal (f t) t a|^2 ∂P) ≤
      (9+4*ballCap)*K^2*d^θ := by
  have hk := (abs_nonneg _).trans (hb 0)
  let b := fun z : GasState => a z.2/K
  have hbm : Measurable b := (ha.comp measurable_snd).div_const K
  have hbu (x : GasState) : |b x| ≤ 1 := by
    unfold b
    rcases hk.eq_or_lt with he|he
    · simp [← he]
    rw [abs_div,abs_of_pos he,div_le_iff₀ he,one_mul]
    exact hb _
  have he (v : R3) : a v = K*(a v/K) := by
    by_cases hK : K = 0
    · have hv := hb v; rw [hK] at hv
      simp [hK,abs_nonpos_iff.mp hv]
    field_simp
  have hm' : (∫ z, gasSection f t z*a z.2) = K*(∫ z, gasSection f t z*b z) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      dsimp [b]; rw [mul_left_comm K,← he])
  have he' (z : Cloud) : |empiricalVelocity d a z - signal (f t) t a|^2 =
      K^2*(readout (cloudTest b) d z - ∫ x, gasSection f t x*b x)^2 := by
    have hv : (∑ i, a (z.2.2 i)) = K*∑ i, cloudTest b z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => he _
    rw [sq_abs,empiricalVelocity,hw.velocitySignal ht ha hb,hm',hv,readout]
    ring
  simp_rw [he']
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hw.empiricalUnit hp ht hd hq h₁ hi ho hm hc hbm hbu)
    (sq_nonneg K)).trans_eq (by ring)
end P23081
