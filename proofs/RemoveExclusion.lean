import TupleCollision
open MeasureTheory Real Set Filter Metric
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ η : ℝ} {f : GasField} {s : ℕ} {p : GasTuple s → ℝ}

noncomputable def restrictedProduct (f : GasField) (t d : ℝ) {s : ℕ} : GasTuple s → ℝ :=
  (permitted d s).indicator (tupleDensity f t)

theorem CloudWindow.excludedMass (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : 0 ≤ d) (s : ℕ) :
    (∫ x : GasTuple s in (permitted d s)ᶜ, tupleDensity f t x) ≤ (s:ℝ)^2*(ballCap*d^3) := by
  have hn (z : GasState) : 0 ≤ gasSection f t z := hw.mild.nonneg t ht _ _
  haveI : IsProbabilityMeasure (profileLaw (gasSection f t)) :=
    densityProbability hn (hw.sectionInt ht) (hw.unitMass hp ht)
  have he := tupleHitBound _ (mul_nonneg ballCapNonneg (pow_nonneg hd 3)) (hw.spatialBall ht hd) s
  rw [hw.tupleLaw ht s,densityEvent (fun x => (hw.tuplePositive ht x).le) (hw.tupleInt ht s)
    (permittedMeas d s).compl] at he
  exact he

theorem CloudWindow.removeExclusion (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : 0 ≤ d) (hi : Integrable p)
    (hc : (∫ x, |p x-restrictedProduct f t d x|) ≤ η) :
    (∫ x, |p x-tupleDensity f t x|) ≤ η+(s:ℝ)^2*(ballCap*d^3) := by
  have hm := permittedMeas d s
  have hb := hw.tupleInt ht s
  have hj := (hi.sub (hb.indicator hm)).abs
  have hk := hb.indicator hm.compl
  refine le_trans (integral_mono (hi.sub hb).abs (hj.add hk) ?_) ?_
  · intro x
    change |p x-tupleDensity f t x| ≤ |p x-(permitted d s).indicator (tupleDensity f t) x| +
      (permitted d s)ᶜ.indicator (tupleDensity f t) x
    by_cases hx : x ∈ permitted d s
    · simp [hx]
    simpa [hx,abs_of_pos (hw.tuplePositive ht x)] using abs_sub (p x) (tupleDensity f t x)
  simp only [Pi.add_apply]
  rw [integral_add hj hk,integral_indicator hm.compl]
  exact add_le_add hc (hw.excludedMass hp ht hd s)

noncomputable def exclusionFactor := 1+4*ballCap

theorem CloudWindow.tupleError (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : (s:ℝ) ≤ |log d|) (hi : Integrable p)
    (hc : (∫ x, |p x-restrictedProduct f t d x|) ≤ d^θ) :
    (∫ x, |p x-tupleDensity f t x|) ≤ exclusionFactor*d^θ := by
  refine (hw.removeExclusion hp ht hd.1.le hi hc).trans ?_
  have he : d ≤ d^θ := by simpa using Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hq.2
  have hh := mul_le_mul_of_nonneg_right (logCountScale hd hs) (mul_nonneg ballCapNonneg hd.1.le)
  have hu := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hd.1.le hd.2).trans he) ballCapNonneg
  unfold exclusionFactor
  nlinarith
end P23081
