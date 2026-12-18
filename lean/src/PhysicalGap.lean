import RiskSplit
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}

noncomputable def physicalError (d l a η ρ R K : ℝ) (N k s : ℕ) :=
  2*((gapRate d l a η ρ R K N k + (s:ℝ)^2*riskCharge d η R)*exp (s*(2*a*tiltCost)) +
    exp (s*((1/8)*tiltCost)-(1/8-2*a)*R^2))

theorem GapScale.physicalGap (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ha : a ≤ 1/16) (ht : t ∈ Ioc 0 U) (hs : s+k ≤ N) :
    (∫ x : GasTuple s, |physicalSeries f d t x - tupleDensity f t x|) ≤
      physicalError d l a η ρ R K N k s := by
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.trans hU⟩
  have hz : t ∈ Icc 0 1 := ⟨ht.1.le,by linarith [ht'.2,hw.time.small]⟩
  have hb' : 2*a ∈ Icc 0 (1/8:ℝ) := ⟨by linarith [g.tilt.1],by linarith⟩
  have hk := (exp_pos _).le.trans (g.rate (ht.1.le.trans ht.2) k)
  have hi := (hw.physicalDensity hp g.diam ht.1.le s).2.int.sub' (hw.tupleInt ht' s)
  refine riskSplit hi hb' ⟨hb'.2,le_rfl⟩ g.diam hz g.cutoff hk ?_ ?_
  · filter_upwards [g.diagonal hw hp hb hU ht hs] with x hx
    intro hc
    have hh : a+spatialSlope*t ≤ 2*a := by
      linarith [g.room,g.tilt.1,log_nonneg g.amp.1,mul_le_mul_of_nonneg_left ht.2 spatialSlopePos.le]
    exact (hx hc).trans (mul_le_mul_of_nonneg_left (tiltMono hh t x) (by positivity))
  filter_upwards [deepDomainAE g.diam ht.1.le s,incomingSeriesAE g.diam ht.1.le f s] with x hx he
  change |physicalSeries f d t x - tupleDensity f t x| ≤ _
  rw [← he,two_mul]
  exact (g.basic hw hp hb hU ht hx x).trans (add_le_add
    (tiltMono (by linarith [g.tilt.1]) t x) (tiltMono (by linarith [g.tilt.1]) t x))

theorem physicalErrorLog (hd : d ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log d|) (ha : 0 ≤ a)
    (hg : 0 ≤ gapRate d l a η ρ R K N k)
    (hE : (b+(1/8)*tiltCost)*|log d| ≤ (1/8-2*a)*R^2) :
    physicalError d l a η ρ R K N k s ≤
      2*((gapRate d l a η ρ R K N k + |log d|^2*riskCharge d η R)*d^(-(2*a*tiltCost)) + d^b) := by
  have hc := riskChargePos d η R
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) hc))
    (tiltMassLog hd hs (by positivity)) (exp_pos _).le (by positivity)) ?_) (by norm_num)
  rw [rpow_def_of_pos hd.1,exp_le_exp]
  have hh := mul_le_mul_of_nonneg_right hs (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/8) tiltCostNonneg)
  rw [abs_of_nonpos (log_nonpos hd.1.le hd.2)] at hh hE
  linarith
end P23081
