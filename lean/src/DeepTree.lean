import DeepLaw
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t U : ℝ} {f : GasField} {s : ℕ}

theorem CloudWindow.deepTree (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hU : U ≤ treeWindow) :
    TreeExpansion (deepDomain d) (incomingSeries f d) d treeRadius treeSlope U := by
  intro s t ht x hx
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t
    refine ⟨fun _ => x,by simp,?_⟩
    simpa [incomingZero] using hw.startTreeCap hp d x
  by_cases hc : x ∈ closedTuple d s
  · obtain ⟨y,L,htrack⟩ := deepTrackExists hd h0 hx hc
    have ha := htrack.children
    have htk := htrack.segments.balance
    obtain ⟨hm,hy,_⟩ := htk
    have hh : incomingSeries f d s t x = incomingSeries f d s 0 (y 0) +
        ∫ r in Ioc 0 t, ∑ i : Fin s, signedBranch d (incomingSeries f d (s+1) r) (y r) i := by
      exact hw.sumSectorBalance hd (ht.2.trans hU) htrack.segments.balance
        (htrack.segments.incoming hd h0 f) (htrack.sectorLaw hd h0 (ht.2.trans hU) hw)
    have hE (r) (hr : r ∈ Icc 0 t) : treeEnergy (y r) = treeEnergy x := (hy r hr).kinetic.symm
    refine ⟨y,?_,?_⟩
    · filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with r hr hu
      exact ⟨hE r ⟨hu.1.le,hu.2⟩,hr⟩
    rw [hh,incomingZero]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hE 0 (left_mem_Icc.mpr ht.1)]
      exact hw.startTreeCap hp d (y 0)
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (hw.absFluxTime hd (ht.2.trans hU) hm hy) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact signedBound (hw.fluxVelocityInt hd ⟨hr.1.le,hr.2.trans (ht.2.trans hU)⟩ (y r))
  refine ⟨fun _ => x,Eventually.of_forall fun r => ⟨rfl,fun i => Eventually.of_forall fun w =>
    Eventually.of_forall fun n => Or.inr (mt (attachClosedSub x i w n) hc)⟩,?_⟩
  rw [incomingOverlap hd f t hc,abs_zero]
  exact add_nonneg (treeCapNonneg (zero_le_one.trans treeRadiusOne) _ _ _ _)
    (integral_nonneg fun r => Finset.sum_nonneg fun i _ => integral_nonneg fun w =>
      integral_nonneg fun n => mul_nonneg (abs_nonneg _) (abs_nonneg _))
end P23081
