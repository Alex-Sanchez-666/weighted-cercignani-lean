import SectorAngles
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {s : ℕ}

theorem CloudWindow.sectorBranchPair (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ∈ Icc 0 treeWindow) (x : GasTuple s) (i : Fin s) :
    PairedSeries (fun k => signedBranch d (fluxTerm f d k (s+1) t) x i)
      (fun k => branchIntegral d (fluxTerm f d k (s+1) t) x i)
      (signedBranch d (incomingSeries f d (s+1) t) x i)
      (branchIntegral d (incomingSeries f d (s+1) t) x i) := by
  have hi : Integrable (fun w => ∫ n, |inFlux f d t x i w n| ∂surface) := by
    simp only [inFlux,abs_mul]
    exact hf.fluxVelocityInt hd ht x i
  have hh := PairedSeries.integral (μ := volume)
    (u := fun k w => ∫ n, sectorFlux f d k t x i w n ∂surface)
    (v := fun k w => ∫ n, |sectorFlux f d k t x i w n| ∂surface)
    (a := fun w => ∫ n, inFlux f d t x i w n ∂surface)
    (Eventually.of_forall fun w => hf.sectorAnglePair hd ht x i w)
    (fun k => hf.sectorAngleMeas hd k i measurable_const measurable_const measurable_id measurable_id)
    (fun k => hf.sectorAngleMeas hd k i measurable_const measurable_const measurable_id
      (show Measurable (fun a : ℝ => |a|) by fun_prop)) hi
  simp only [sectorFlux,inFlux,abs_mul] at hh
  exact hh

noncomputable def fluxAlong (d t : ℝ) (y : ℝ → GasTuple s) (p : TreeField) :=
  ∫ r in Ioc 0 t, ∑ i : Fin s, signedBranch d (p (s+1) r) (y r) i

noncomputable def absAlong (d t : ℝ) (y : ℝ → GasTuple s) (p : TreeField) :=
  ∫ r in Ioc 0 t, ∑ i : Fin s, branchIntegral d (p (s+1) r) (y r) i

theorem CloudWindow.sectorTimePair (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ≤ treeWindow) {x : GasTuple s} {y : ℝ → GasTuple s} (hy : BalanceTrack d t x y) :
    PairedSeries (fun k => fluxAlong d t y (fluxTerm f d k))
      (fun k => absAlong d t y (fluxTerm f d k))
      (fluxAlong d t y (incomingSeries f d)) (absAlong d t y (incomingSeries f d)) := by
  unfold fluxAlong absAlong
  apply PairedSeries.integral _ _ _ (hf.absFluxTime hd ht hy.1 hy.2.1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact PairedSeries.sum fun i _ => hf.sectorBranchPair hd ⟨hr.1.le,hr.2.trans ht⟩ (y r) i
  · intro k
    exact Finset.measurable_fun_sum _ fun i _ =>
      hf.sectorBranchMeas hd k i measurable_id hy.1 measurable_id
  intro k
  apply Finset.measurable_fun_sum
  intro i _
  have hh := hf.sectorBranchMeas hd k i measurable_id hy.1
    (show Measurable (fun a : ℝ => |a|) by fun_prop)
  simp only [sectorFlux,abs_mul] at hh
  exact hh
end P23081
