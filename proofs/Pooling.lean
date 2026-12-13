import ParticleDensity
open MeasureTheory Real Filter Set
namespace P23081

structure Pooling (P : Measure Cloud) (U : Measure GasState) (n : ℝ) : Prop where
  pos : 0 < n
  test : ∀ a : GasState → ℝ, Measurable a → Integrable a U →
    Integrable (particleSum a) P ∧ (∫ z, particleSum a z ∂P) = n*(∫ x, a x ∂U)

variable {P : Measure Cloud} {U : Measure GasState} {n d : ℝ} {q : GasState → ℝ}

theorem FirstIntensity.pooling (h : FirstIntensity d P q) (hd : 0 < d) (hm : Measurable q)
    (hn : ∀ x, 0 ≤ q x) (hi : Integrable q) (hp : 0 < ∫ z, q z) :
    Pooling P (profileLaw (normalizedOne q)) (∫ z, count z ∂P) := by
  have he := h.total hi
  have hx := (hm.div_const (∫ z, q z)).ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, ENNReal.ofReal (q x/(∫ z, q z)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hnbar := pos_of_mul_pos_right (show 0 < d^2*(∫ z, count z ∂P) by rwa [he]) (sq_nonneg d)
  refine ⟨hnbar,?_⟩
  intro a ha hj
  unfold profileLaw normalizedOne at hj ⊢
  rw [integrable_withDensity_iff_integrable_smul' hx hf] at hj
  rw [integral_withDensity_eq_integral_toReal_smul hx hf]
  simp only [ENNReal.toReal_ofReal (div_nonneg (hn _) hp.le),smul_eq_mul,div_mul_eq_mul_div] at hj ⊢
  have ht : Integrable (fun x => q x*a x) := by
    simpa only [div_mul_cancel₀ _ hp.ne'] using hj.mul_const (∫ z, q z)
  obtain ⟨hu,hv⟩ := h a ha ht
  refine ⟨hu,?_⟩
  rw [integral_div,← hv,mul_div_assoc',← he]
  field_simp

variable [IsProbabilityMeasure U]
theorem Pooling.reflect (h : Pooling P U n) {a : GasState → ℝ}
    (hm : Measurable a) (ha : ∀ x, 0 ≤ a x) (hi : Integrable (particleSum a) P) :
    Integrable a U := by
  let b := fun (k : ℕ) x => min (a x) (k:ℝ)
  have hb (k) : Measurable (b k) := hm.min measurable_const
  have hn (k x) : 0 ≤ b k x := le_min (ha x) (Nat.cast_nonneg k)
  have hj (k) : Integrable (b k) U :=
    (integrable_const (k:ℝ)).mono' (hb k).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hn k x)]; exact min_le_right _ _)
  have hl (k) : (∫ x, b k x ∂U) ≤ (∫ z, particleSum a z ∂P)/n := by
    obtain ⟨hh,he⟩ := h.test _ (hb k) (hj k)
    rw [le_div_iff₀ h.pos,mul_comm,← he]
    exact integral_mono hh hi (fun z => Finset.sum_le_sum fun _ _ => min_le_left _ _)
  have he (x) : ENNReal.ofReal (a x) = ⨆ k, ENNReal.ofReal (b k x) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (a x)
    refine le_antisymm (le_iSup_of_le k ?_) (iSup_le fun i => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    simp [b,min_eq_left hk.le]
  have ht : (∫⁻ x, ENNReal.ofReal (a x) ∂U) < ⊤ := by
    simp_rw [he]
    rw [lintegral_iSup (fun i => (hb i).ennreal_ofReal) (fun i j hij x =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij)))]
    refine lt_of_le_of_lt (iSup_le fun k => ?_) (ENNReal.ofReal_lt_top (r := (∫ z, particleSum a z ∂P)/n))
    rw [← ofReal_integral_eq_lintegral_ofReal (hj k) (Eventually.of_forall (hn k))]
    exact ENNReal.ofReal_le_ofReal (hl k)
  simpa only [ENNReal.toReal_ofReal (ha _)] using
    integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable ht.ne
end P23081
