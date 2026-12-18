import SeriesSupport
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}

theorem CloudWindow.movingMass (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (t : ℝ) (s : ℕ) :
    let P := (initialEnsemble h e d).map (fun z => evolve d z t)
    Integrable (sampleWeight d s) P ∧
    (∫ z, sampleWeight d s z ∂P) ∈ Icc (1-(s*excludedCoeff*d+(s:ℝ)^2*d^2)) 1 := by
  haveI := hw.prepared hp
  let Q := preparation (perturb h e)
  obtain ⟨hi,he⟩ := sampleWeightTransport hd Q (evolveAt d t) (Eventually.of_forall fun z => rfl) s
  refine ⟨hi,(pickMassLower hd Q s).trans he.ge,he.le.trans ?_⟩
  have hu := tupleMeanUpper hd s
  have hj := countObservable Q (by positivity : 0 ≤ (d^2)⁻¹) (d := d) (tupleCountNonneg d s)
    (by simpa only [countTerm,mul_one] using
      (show Summable (fun n => countTerm d s (fun _ => 1) n) from hu.1))
  refine hj.2.le.trans ?_
  simpa only [countTerm,mul_one] using hu.2

theorem CloudWindow.physicalMass (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) (s : ℕ) :
    (∫ x : GasTuple s, physicalSeries f d t x) ∈
      Icc (1-(s*excludedCoeff*d+(s:ℝ)^2*d^2)) 1 := by
  obtain ⟨hi,hb⟩ := hw.movingMass hp hd t s
  rwa [← (hw.physicalDensity hp hd ht s).2.mass hi]

def bigSector (s k : ℕ) : Set Cloud := {z | s+k ≤ z.1}

theorem bigMeas (s k : ℕ) : MeasurableSet (bigSector s k) := by
  have hm : Measurable (fun z : Cloud => z.1) := cloudMeas fun n => measurable_const
  exact hm (Set.to_countable (Ici (s+k))).measurableSet

theorem bigFactor {s k r : ℕ} (hk : 2 ≤ d^2*((k:ℝ)-r))
    (z : Cloud) (hz : z ∈ bigSector s k) :
    (2:ℝ)^r * sampleWeight d s z ≤ sampleWeight d (s+r) z := by
  change s+k ≤ z.1 at hz
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast at hk
    have hs : 2 ≤ d^2*((z.1-(s+r):ℕ):ℝ) := by
      refine hk.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have hu : (k:ℝ) ≤ ((z.1-(s+r):ℕ):ℝ)+r := by exact_mod_cast (show k ≤ z.1-(s+r)+r by omega)
      linarith
    have he : sampleWeight d (s+r.succ) z =
        (d^2*((z.1-(s+r):ℕ):ℝ))*sampleWeight d (s+r) z := by
      simp only [sampleWeight,tupleCount,Nat.succ_eq_add_one,← Nat.add_assoc,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
      ring
    rw [he,pow_succ',mul_assoc]
    exact mul_le_mul hs (ih (by nlinarith [sq_nonneg d]))
      (mul_nonneg (by positivity) (sampleWeightNonneg _ _ _)) (by positivity)
end P23081
