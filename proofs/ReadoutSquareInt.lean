import VelocityReadout
open MeasureTheory Real Filter
namespace P23081
variable {P : Measure Cloud} {d K : ℝ} {p : GasTuple 2 → ℝ} {q a : GasState → ℝ}

theorem readoutInt (h₁ : FirstIntensity d P q) (hi : Integrable q)
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ K) :
    Integrable (readout (cloudTest a) d) P :=
  (h₁ a ha (boundedTestInt hi ha hb)).1.const_mul _

theorem readoutSquareInt (h₁ : FirstIntensity d P q) (hi : Integrable q)
    (ho : OrderedDensity P d p) (hm : Measurable p)
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ K) :
    Integrable (fun z => readout (cloudTest a) d z ^ 2) P := by
  have hk := (abs_nonneg _).trans (hb (0,0))
  have hh : Measurable (pairScore a) := by unfold pairScore; fun_prop
  have hv (x : GasTuple 2) : |pairScore a x| ≤ K^2 := by
    rw [pairScore,abs_mul,sq]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hk
  have he : tupleStat d (pairScore a) = fun z => d^4 * offDiag (cloudTest a z) := by
    funext z
    rw [tupleStat,← offDiagEmbedding,← pow_mul]
    rfl
  have hj := (ho.test hm hh (boundedTestInt ho.int hh hv)).1
  rw [he] at hj
  have hsq (x) : |a x ^ 2| ≤ K^2 := by
    rw [sq,abs_mul,sq]; exact mul_le_mul (hb x) (hb x) (abs_nonneg _) hk
  simp_rw [readoutSquare]
  exact ((readoutInt h₁ hi (ha.pow_const 2) hsq).const_mul _).add hj

theorem empiricalSquareInt [IsProbabilityMeasure P] {b : R3 → ℝ}
    (h₁ : FirstIntensity d P q) (hi : Integrable q)
    (ho : OrderedDensity P d p) (hm : Measurable p)
    (ha : Measurable b) (hb : ∀ v, |b v| ≤ K) (m : ℝ) :
    Integrable (fun z => (empiricalVelocity d b z - m)^2) P := by
  let c := (∫ v, b v*M v)+m
  let Y := readout (cloudTest (fun x => b x.2)) d
  have hy : Integrable Y P := readoutInt h₁ hi (ha.comp measurable_snd) (fun x => hb x.2)
  have hz : Integrable (fun z => Y z^2) P :=
    readoutSquareInt h₁ hi ho hm (ha.comp measurable_snd) (fun x => hb x.2)
  have he (z : Cloud) : (empiricalVelocity d b z-m)^2 = Y z^2-2*c*Y z+c^2 := by
    unfold empiricalVelocity Y readout cloudTest c
    ring
  simp_rw [he]
  exact (hz.sub (hy.const_mul (2*c))).add (integrable_const _)
end P23081
