import SeriesTruncation
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {k r : ℕ}

theorem excessControl {X : Type*} [MeasureSpace X] {p u q : X → ℝ}
    (hp : Integrable p) (hu : Integrable u) (hq : Integrable q) :
    (∫ x, |p x-u x|) ≤ (∫ x, u x) - (∫ x, p x) +
      2*((∫ x, max (q x-u x) 0) + ∫ x, |p x-q x|) := by
  have hi : Integrable (fun x => max (q x-u x) 0) := (hq.sub hu).sup (integrable_zero _ _ _)
  have hj := (hp.sub' hq).abs
  have hk : Integrable (fun x => max (q x-u x) 0 + |p x-q x|) := hi.add hj
  rw [← integral_sub hu hp,← integral_add hi hj,← integral_const_mul,
    ← integral_add (hu.sub' hp) (hk.const_mul (2:ℝ))]
  apply integral_mono (hp.sub' hu).abs ((hu.sub' hp).add (hk.const_mul (2:ℝ)))
  intro x
  change |p x-u x| ≤ u x-p x + 2*(max (q x-u x) 0 + |p x-q x|)
  rw [abs_le]
  constructor <;> linarith [le_max_left (q x-u x) 0,le_max_right (q x-u x) 0,
    le_abs_self (p x-q x),abs_nonneg (p x-q x)]

noncomputable def finiteExcess (f : GasField) (d t : ℝ) (k s : ℕ) :=
  ∫ x : GasTuple s, max (truncatedSeries f d t k x - tupleDensity f t x) 0

theorem CloudWindow.finiteError (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 T) (hk : 2 ≤ d^2*((k:ℝ)-r)) (s : ℕ) :
    (∫ x : GasTuple s, |physicalSeries f d t x-tupleDensity f t x|) ≤
      s*excludedCoeff*d+(s:ℝ)^2*d^2 + 2*(finiteExcess f d t k s + 1/(2:ℝ)^r) := by
  obtain ⟨hi,hb⟩ := hw.truncationError hp hd ht.1 hk s
  refine (excessControl (hw.physicalDensity hp hd ht.1 s).2.int (hw.tupleInt ht s) hi).trans ?_
  rw [tupleMass (hw.unitMass hp ht)]
  unfold finiteExcess
  linarith [(hw.physicalMass hp hd ht.1 s).1]

theorem CloudWindow.restrictedErrorLe (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 T) (s : ℕ) :
    (∫ x : GasTuple s, |physicalSeries f d t x-restrictedProduct f t d x|) ≤
      ∫ x : GasTuple s, |physicalSeries f d t x-tupleDensity f t x| := by
  have hi := (hw.physicalDensity hp hd ht.1 s).2.int
  have hj := hw.tupleInt ht s
  apply integral_mono (hi.sub' (hj.indicator (permittedMeas d s))).abs (hi.sub' hj).abs
  intro x
  by_cases hx : x ∈ permitted d s
  · simp [hx]
  simp [hx,physicalOutside hx]
end P23081
