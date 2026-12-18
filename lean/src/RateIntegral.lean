import RateMeas
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem CloudWindow.rowPair (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (hr : r ∈ Icc 0 treeWindow) (k : ℕ) (X : ℝ → GasTuple s) (i : Fin s) :
    RatePair (rateFactor d k) (fun b => flightRow f d k b X i r)
      (d^2 * signedBranch d (rawTerm f d k (s+1) r) (X r) i)
      (branchIntegral d (incomingSeries f d (s+1) r) (X r) i) := by
  have hi : Integrable (fun w => ∫ n, |inFlux f d r (X r) i w n| ∂surface) := by
    simp only [inFlux,abs_mul]
    exact hw.fluxVelocityInt hd hr (X r) i
  have hh := RatePair.integral (Eventually.of_forall fun w =>
    RatePair.integral (Eventually.of_forall fun n => hw.ratePoint hd k r (X r) i w n)
      (fun b => hw.rateMeas hd k b i measurable_const measurable_const measurable_const measurable_id)
      (hw.fluxAngleInt hd hr (X r) i w).abs)
    (fun b => hw.rateAngleMeas hd k b i measurable_const measurable_const measurable_id) hi
  simp only [integral_const_mul,inFlux,abs_mul] at hh
  exact hh

theorem CloudWindow.totalPair (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ≤ treeWindow) (hy : BalanceTrack d t x X) (k : ℕ) :
    RatePair (rateFactor d k) (fun b => totalRate f d t k b X)
      (d^2 * fluxAlong d t X (rawTerm f d k)) (absAlong d t X (incomingSeries f d)) := by
  have hm (b i) := hw.rateRowMeas hd k b i hy.1
  have hh := RatePair.integral ((ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))).mono
    fun r hr => RatePair.sum fun i => hw.rowPair hd ⟨hr.1.le,hr.2.trans ht⟩ k X i)
    (fun b => Finset.measurable_fun_sum _ (fun i _ => hm b i))
    (hw.absFluxTime hd ht hy.1 hy.2.1)
  simp only [← Finset.mul_sum,integral_const_mul,show ∀ b, (∫⁻ r in Ioc 0 t, ∑ i, flightRow f d k b X i r) = totalRate f d t k b X from fun b => lintegral_finset_sum _ (fun i _ => hm b i)] at hh
  exact hh
end P23081
