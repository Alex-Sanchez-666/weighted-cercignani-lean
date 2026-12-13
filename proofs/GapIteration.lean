import GapPassage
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

theorem GapScale.start (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (hs : s ≤ N) (ht : t ∈ Ioc 0 U) (hc : ClearPast d η t x)
    (hv : PositionGap (s*d) x y) :
    |coupledGap f d 0 (freeTrack t x 0) (freeTrack t y 0)| ≤
      (N*excludedCoeff*d + (N*d)*(a-log l)⁻¹) * pairFlow a t x y := by
  have ht' := ht.1.le.trans ht.2
  have hs' : (s:ℝ) ≤ N := by exact_mod_cast hs
  have hs₁ := mul_le_mul_of_nonneg_right hs' g.diam.le
  have hs₂ := sub_pos.mpr (g.slack ht')
  have hs₃ := excludedPos
  have hd := g.diam
  have hh := hw.tiltStart hp hd g.amp.1 hb (g.slack ht') (hc.permit ⟨le_rfl,ht.1⟩)
    (hv.free t 0) ⟨by positivity,hs₁.trans g.depth⟩
  rw [pairWeightFree] at hh
  exact hh.trans (mul_le_mul (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' hs₃.le) hd.le)
    (mul_le_mul_of_nonneg_right hs₁ (by positivity))) (pairFlowLower ht.1.le a x y)
      (pairWeightPos _ _ _ _).le (by positivity))

theorem GapScale.iterate (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T) (k : ℕ) :
    GapEstimate f d U a η (gapRate d l a η ρ R K N k) N k := by
  induction k with
  | zero =>
    intro s hs t ht x y hx hc hv
    have h₀ := (exp_pos _).le.trans (g.loss (ht.1.le.trans ht.2))
    refine (g.crude hw hp hb hU ht hx y).trans
      (le_mul_of_one_le_left (pairFlowPos _ _ _ _).le ?_)
    rw [gapRate,pow_zero]
    linarith
  | succ k ih =>
    intro s hs t ht x y hx hc hv
    have hu := ht.1.le.trans ht.2
    rcases le_total (R^2) (treeEnergy x) with he|he
    · exact g.high hw hp hb hU ht hx hv.1 he (g.rate hu (k+1))
    rw [hw.gapLaw hp g.diam ⟨ht.1.le,ht.2.trans hU⟩
      (ht.2.trans (g.short.trans windowShort)) hx (hc.closed g.diam ht.1) hc.segment hv.1]
    have h₁ := g.start hw hp hb hU (by omega : s ≤ N) ht hc hv
    have h₂ := g.passage hw hp hb hU (g.rate hu k) ih hs ht hc hv he hx
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_mul,gapRateStep]
    apply mul_le_mul_of_nonneg_right _ (pairFlowPos _ _ _ _).le
    unfold gapLoss
    linarith [exp_pos (-(a-a/2)*R^2)]

theorem GapScale.diagonal (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ht : t ∈ Ioc 0 U) (hs : s+k ≤ N) :
    ∀ᵐ x : GasTuple s, ClearPast d η t x →
      |physicalSeries f d t x - tupleDensity f t x| ≤
        (2*gapRate d l a η ρ R K N k) * tiltTuple (a+spatialSlope*t) t x := by
  filter_upwards [deepDomainAE g.diam ht.1.le s,incomingSeriesAE g.diam ht.1.le f s] with x hx he
  intro hc
  have hv : PositionGap (s*d) x x := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) g.diam.le
  rw [← he]
  refine (g.iterate hw hp hb hU k s hs t ht x x hx hc hv).trans ?_
  have hh : growing (tiltTuple a t x) (treeEnergy x) t ≤ tiltTuple (a+spatialSlope*t) t x := by
    rw [tiltRaise,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (energyWeight t x) (mul_nonneg spatialSlopePos.le ht.1.le)
  rw [pairFlow,growing,pairWeight,← two_mul,mul_assoc,← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num)
    ((exp_pos _).le.trans (g.rate (ht.1.le.trans ht.2) k)))
end P23081
