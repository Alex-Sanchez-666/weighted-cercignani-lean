import RiskCover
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
open Metric

theorem tiltMono (ha : a ≤ b) (t : ℝ) (x : GasTuple s) : tiltTuple a t x ≤ tiltTuple b t x := by
  simpa using tiltHigh ha t (treeEnergyNonneg x)

theorem riskSplit {p : GasTuple s → ℝ} (hp : Integrable p)
    (ha : a ∈ Icc 0 (1/8:ℝ)) (hu : u ∈ Icc a (1/8:ℝ))
    (hd : 0 < d) (ht : t ∈ Icc 0 1) (hR : 0 < R) (hH : 0 ≤ H)
    (hg : ∀ᵐ x, ClearPast d η t x → |p x| ≤ 2*H*tiltTuple a t x)
    (hb : ∀ᵐ x, |p x| ≤ 2*tiltTuple a t x) :
    (∫ x, |p x|) ≤ 2*((H + (s:ℝ)^2*riskCharge d η R)*exp (s*(a*tiltCost)) +
      exp (s*(u*tiltCost)-(u-a)*R^2)) := by
  let F := tiltTuple a t (s := s)
  let S := riskUnion d η R s
  let P := {x : GasTuple s | R^2 ≤ tupleWeight t x}
  have hS : MeasurableSet S := riskUnionMeas _ _ _ _
  have hP : MeasurableSet P := measurableSet_le measurable_const (tupleWeightMeas s t)
  have hi : Integrable F := (tiltIntegralBound ha t s).1
  have hh : (∫ x, |p x|) ≤ ∫ x, 2 * (H * F x + S.indicator F x + P.indicator F x) := by
    apply integral_mono_ae hp.abs ((((hi.const_mul H).add (hi.indicator hS)).add
      (hi.indicator hP)).const_mul 2)
    filter_upwards [hg,hb] with x hx hy
    have hf : 0 ≤ F x := (tiltPos _ _ _).le
    have h₀ : 0 ≤ S.indicator F x := indicator_nonneg (fun _ _ => (tiltPos _ _ _).le) _
    have h₁ : 0 ≤ P.indicator F x := indicator_nonneg (fun _ _ => (tiltPos _ _ _).le) _
    change |p x| ≤ 2 * (H * F x + S.indicator F x + P.indicator F x)
    change |p x| ≤ 2 * F x at hy
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs]; linarith [mul_nonneg hH hf]
    by_cases hu' : x ∈ P
    · rw [indicator_of_mem hu']; linarith [mul_nonneg hH hf]
    have hz : tupleWeight t x ≤ R^2 := le_of_not_ge hu'
    have hj : |p x| ≤ 2*H*F x := hx (outsideRisk hd ht hR hz hs)
    linarith
  have hj := integral_add ((hi.const_mul H).add (hi.indicator hS)) (hi.indicator hP)
  simp only [Pi.add_apply] at hj
  rw [integral_const_mul,hj,integral_add (hi.const_mul H) (hi.indicator hS),integral_const_mul,
    integral_indicator hS,integral_indicator hP] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (tiltWeightTail ha hu t (R^2) s)) (by norm_num))
  rw [add_mul,mul_assoc ((s:ℝ)^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (tiltIntegralBound ha t s).2 hH)
    (riskMass ha t d η R s)
end P23081
