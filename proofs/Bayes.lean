import GeneralExpansion
open MeasureTheory Set Real
namespace P23081
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def risks (P Q : Measure X) : Set ℝ :=
  {r | ∃ s : Set X, MeasurableSet s ∧ (P.real s + Q.real sᶜ)/2 = r}

noncomputable def bayes (P Q : Measure X) := sInf (risks P Q)

theorem riskMap (P Q : Measure X) {f : X → Y} (hf : Measurable f) :
    risks (P.map f) (Q.map f) ⊆ risks P Q := by
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨f ⁻¹' s,hf hs,?_⟩
  simp only [Measure.real,Measure.map_apply hf hs,Measure.map_apply hf hs.compl,preimage_compl]

theorem reversibleBayes (P Q : Measure X) {f : X → Y} {g : Y → X}
    (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ᵐ x ∂P, g (f x) = x) (hq : ∀ᵐ x ∂Q, g (f x) = x) :
    bayes (P.map f) (Q.map f) = bayes P Q := by
  have h := riskMap (P.map f) (Q.map f) hg
  have ep : (P.map f).map g = P := by
    rw [Measure.map_map hg hf,Measure.map_congr (show g ∘ f =ᵐ[P] id from hp),Measure.map_id]
  have eq : (Q.map f).map g = Q := by
    rw [Measure.map_map hg hf,Measure.map_congr (show g ∘ f =ᵐ[Q] id from hq),Measure.map_id]
  rw [ep,eq] at h
  unfold bayes
  rw [Subset.antisymm (riskMap P Q hf) h]

noncomputable def clipExp (x : ℝ) := min 1 (exp x)

theorem clipInt {P : Measure X} [IsFiniteMeasure P] {Z : X → ℝ} (hz : Measurable Z) :
    Integrable (fun x => clipExp (Z x)) P := by
  apply (integrable_const (μ := P) (1:ℝ)).mono'
  · unfold clipExp; fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold clipExp; positivity)]
  exact min_le_left _ _

theorem likelihoodBayes {P Q : Measure X} [IsFiniteMeasure P] {Z : X → ℝ}
    (hz : Measurable Z) (hi : Integrable (fun x => exp (Z x)) P)
    (he : ∀ s : Set X, MeasurableSet s → Q.real s = ∫ x in s, exp (Z x) ∂P) :
    bayes P Q = (∫ x, clipExp (Z x) ∂P)/2 := by
  apply IsLeast.csInf_eq
  have hc := clipInt (P := P) hz
  have one (s : Set X) : P.real s = ∫ _ in s, (1:ℝ) ∂P := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  constructor
  · let s := {x | 1 ≤ exp (Z x)}
    have hs : MeasurableSet s := measurableSet_le measurable_const hz.exp
    refine ⟨s,hs,?_⟩
    rw [one s,he _ hs.compl,← integral_add_compl hs hc]
    congr 2
    · exact setIntegral_congr_fun hs (fun x hx => (min_eq_left hx).symm)
    · exact setIntegral_congr_fun hs.compl (fun x hx =>
        (min_eq_right (le_of_not_ge (show ¬ 1 ≤ exp (Z x) from hx))).symm)
  · rintro _ ⟨s,hs,rfl⟩
    rw [one s,he _ hs.compl,← integral_add_compl hs hc]
    exact div_le_div_of_nonneg_right (add_le_add
      (integral_mono hc.integrableOn (integrable_const _) (fun x => min_le_left _ _))
      (integral_mono hc.integrableOn hi.integrableOn (fun x => min_le_right _ _))) (by norm_num)
end P23081
