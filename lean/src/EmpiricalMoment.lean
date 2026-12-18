import BoundedTest
open MeasureTheory Real Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ : ℝ} {f : GasField} {P : Measure Cloud}
    {p : GasTuple 2 → ℝ} {q a : GasState → ℝ}

noncomputable def cloudTest (a : GasState → ℝ) (z : Cloud) (i : Fin z.1) :=
  a (z.2.1 i,z.2.2 i)

theorem FirstIntensity.read (h₁ : FirstIntensity d P q) (hi : Integrable q)
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    Integrable (readout (cloudTest a) d) P ∧
    (∫ z, readout (cloudTest a) d z ∂P) = ∫ x, q x*a x := by
  obtain ⟨hj,he⟩ := h₁ a ha (unitTestInt hi ha hb)
  refine ⟨hj.const_mul _,?_⟩
  unfold readout
  rw [integral_const_mul]
  exact he

theorem OrderedDensity.readPair (ho : OrderedDensity P d p) (hm : Measurable p)
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    Integrable (fun z => d^4 * offDiag (cloudTest a z)) P ∧
    (∫ z, d^4 * offDiag (cloudTest a z) ∂P) = ∫ x, p x*pairScore a x := by
  have he : tupleStat d (pairScore a) = fun z => d^4 * offDiag (cloudTest a z) := by
    funext z
    rw [tupleStat,← offDiagEmbedding,← pow_mul]
    rfl
  rw [← he]
  have hh : Measurable (pairScore a) := by unfold pairScore; fun_prop
  have hv (x : GasTuple 2) : |pairScore a x| ≤ 1 := by
    rw [pairScore,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hb _)
  exact ho.test hm hh (unitTestInt ho.int hh hv)

theorem CloudWindow.empiricalUnit [IsProbabilityMeasure P]
    (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Set.Icc 0 T) (hd : d ∈ Set.Ioc 0 1) (hq : θ ∈ Set.Ioc 0 1)
    (h₁ : FirstIntensity d P q) (hi : Integrable q)
    (ho : OrderedDensity P d p) (hm : Measurable p)
    (hc : (∫ z, |q z-gasSection f t z|) + (∫ x, |p x-restrictedProduct f t d x|) ≤ 2*d^θ)
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    (∫ z, (readout (cloudTest a) d z - ∫ x, gasSection f t x*a x)^2 ∂P) ≤
      (9+4*ballCap)*d^θ := by
  have he : d ≤ d^θ := by simpa using Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hq.2
  have hd₂ := (mul_le_of_le_one_right hd.1.le hd.2).trans he
  have ht₁ := Real.rpow_le_one hd.1.le hd.2 hq.1.le
  have hu (x : GasState) : 0 ≤ gasSection f t x := hw.mild.nonneg t ht _ _
  have hj := hw.sectionInt ht
  have hv := hw.unitMass hp ht
  have hq₁ := hc.trans' (le_add_of_nonneg_right (integral_nonneg fun x => abs_nonneg _))
  have hp₂ := hc.trans' (le_add_of_nonneg_left (integral_nonneg fun x => abs_nonneg _))
  have hsq (x) : |a x ^ 2| ≤ 1 := by
    rw [sq,abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hb x)).trans (hb x)
  obtain ⟨h₁i,h₁e⟩ := h₁.read hi ha hb
  obtain ⟨hsi,hse⟩ := h₁.read hi (ha.pow_const 2) hsq
  obtain ⟨h₂i,h₂e⟩ := ho.readPair hm ha hb
  rw [show (9+4*ballCap)*d^θ = 9*d^θ+4*ballCap*d^θ by ring]
  apply particleMSE (cloudTest a) (by simpa [sq] using hd₂)
    (unitTestMean hj hu hv ha hb) h₁i hsi h₂i
  · refine hse.trans_le ?_
    linarith [(abs_le.mp (unitTestMean hj hu hv (ha.pow_const 2) hsq)).2,
      (abs_le.mp ((unitTestError hi hj (ha.pow_const 2) hsq).trans hq₁)).2]
  · rw [h₁e]
    exact (unitTestError hi hj ha hb).trans hq₁
  rw [h₂e,← pairScoreMean]
  have hh : Measurable (pairScore a) := by unfold pairScore; fun_prop
  have hb₂ (x : GasTuple 2) : |pairScore a x| ≤ 1 := by
    rw [pairScore,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hb _)
  refine ((unitTestError ho.int (hw.tupleInt ht 2) hh hb₂).trans
    (hw.removeExclusion hp ht hd.1.le ho.int hp₂)).trans ?_
  have hd₃ : d^3 ≤ d^θ := by
    rw [pow_succ,sq]
    exact (mul_le_of_le_one_right (mul_nonneg hd.1.le hd.1.le) hd.2).trans hd₂
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hd₃ ballCapNonneg]
end P23081
