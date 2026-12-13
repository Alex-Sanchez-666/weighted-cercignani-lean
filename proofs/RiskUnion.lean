import RiskLaw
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

def riskEvent (d η R : ℝ) (i j : Fin s) := {x : GasTuple s | i ≠ j ∧ x i ∈ pairRisk d η R (x j)}
def riskUnion (d η R : ℝ) (s : ℕ) := ⋃ p : Fin s × Fin s, riskEvent d η R p.1 p.2

theorem riskUnionMeas (d η R : ℝ) (s : ℕ) : MeasurableSet (riskUnion d η R s) := by
  apply MeasurableSet.iUnion
  intro p
  by_cases h : p.1 = p.2
  · simp [riskEvent,h]
  simpa only [riskEvent,ne_eq,h,not_false_eq_true,true_and] using
    pairRiskMeas (measurable_pi_apply p.1) (measurable_pi_apply p.2) d η R

theorem riskEventBound (ha : a ∈ Icc 0 (1/8:ℝ)) (t d η R : ℝ) (i j : Fin s) :
    sample (profileLaw (tiltOne a t)) s (riskEvent d η R i j) ≤
      ENNReal.ofReal (riskCharge d η R * exp (s*(a*tiltCost))) := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hij : j = i
    · simp [riskEvent,hij]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
    let P := profileLaw (tiltOne a t)
    haveI : IsFiniteMeasure P := tiltFinite ha t
    let F := {z : GasState × GasTuple m | z.1 ∈ pairRisk d η R (z.2 k)}
    have hm : MeasurableSet F :=
      pairRiskMeas measurable_fst ((measurable_pi_apply k).comp measurable_snd) _ _ _
    have hh := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => P) i
    refine le_trans (measure_mono (t := (MeasurableEquiv.piFinSuccAbove (fun _ => GasState) i) ⁻¹' F)
      (fun _ hx => hx.2)) ?_
    change sample P (m+1) _ ≤ _
    rw [sample,hh.measure_preimage hm.nullMeasurableSet,Measure.prod_apply_symm hm]
    refine (lintegral_mono (g := fun _ : GasTuple m => ENNReal.ofReal (riskCharge d η R)) ?_).trans ?_
    · intro y
      change P (pairRisk d η R (y k)) ≤ _
      exact riskOne ha.2 t d η R (y k)
    rw [lintegral_const,ENNReal.ofReal_mul (riskChargePos _ _ _)]
    apply mul_le_mul_left'
    refine (tiltTotal ha t m).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (by simp) (mul_nonneg ha.1 tiltCostNonneg)

theorem riskMass (ha : a ∈ Icc 0 (1/8:ℝ)) (t d η R : ℝ) (s : ℕ) :
    (∫ x in riskUnion d η R s, tiltTuple a t x) ≤
      (s:ℝ)^2 * (riskCharge d η R * exp (s*(a*tiltCost))) := by
  rw [← densityEvent (fun x => (tiltPos a t x).le) (tiltIntegralBound ha t s).1
    (riskUnionMeas d η R s),← tiltSample ha]
  have hh := (measure_iUnion_fintype_le (sample (profileLaw (tiltOne a t)) s)
    (fun p : Fin s × Fin s => riskEvent d η R p.1 p.2)).trans
      (Finset.sum_le_sum fun p _ => riskEventBound ha t d η R p.1 p.2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at hh
  have hu := ENNReal.toReal_mono (by finiteness) hh
  simpa [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg
    (riskChargePos d η R) (exp_pos (s*(a*tiltCost))).le),sq,riskUnion] using hu
end P23081
