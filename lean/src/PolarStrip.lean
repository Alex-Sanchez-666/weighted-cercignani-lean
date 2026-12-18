import WpEnergy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def strip (d : ℕ) (I : Set ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  I.indicator (fun y => g y / sin y^(d-2)) x

variable {I : Set ℝ} {g : ℝ → ℝ}

lemma strip_meas (d : ℕ) (hi : MeasurableSet I) (hg : Measurable g) :
    Measurable (strip d I g) :=
  (hg.div (measurable_sin.pow_const _)).indicator hi

lemma strip_nonneg (d : ℕ) (h : ∀ x ∈ I, 0 ≤ g x) :
    ∀ x ∈ front, 0 ≤ strip d I g x := by
  intro x hx
  by_cases hi : x ∈ I
  · rw [strip,indicator_of_mem hi]
    exact div_nonneg (h _ hi) (pow_nonneg (Real.sin_pos_of_mem_Ioo (front_sub hx)).le _)
  simp [strip,hi]

lemma strip_polar (d : ℕ) (hI : I ⊆ front) (g : ℝ → ℝ) (x : ℝ) :
    polarWeight d (strip d I g) x = I.indicator g x := by
  by_cases hx : x ∈ I
  · have hh := Real.sin_pos_of_mem_Ioo (front_sub (hI hx))
    rw [polarWeight,strip,indicator_of_mem hx,indicator_of_mem hx,div_mul_cancel₀ _ (by positivity)]
  simp [polarWeight,strip,hx]

lemma strip_int (d : ℕ) (hI : I ⊆ front) (hi : MeasurableSet I) (hg : Measurable g)
    {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F x ∂beta d (strip d I g)) = ∫⁻ x in I, ENNReal.ofReal (g x) * F x := by
  have hm := strip_meas d hi hg
  rw [beta,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  have he := setLIntegral_indicator (μ:=(volume : Measure ℝ)) (t:=front) hi
    (fun x => ENNReal.ofReal (g x) * F x)
  rw [inter_eq_self_of_subset_left hI] at he
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (polarWeight d (strip d I g) x) * F x = _
  rw [strip_polar d hI]
  by_cases hx : x ∈ I <;> simp [hx]

end P23081.V3

