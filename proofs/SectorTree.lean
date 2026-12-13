import SectorBalance
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t U : ℝ} {f : GasField} {s : ℕ}

noncomputable def anchored (hd : 0 < d) (ht : 0 < t) {x : GasTuple s}
    (hx : x ∈ stableDomain d s t) (hc : x ∈ closedTuple d s) :=
  (anchoredTrack hd ht hx hc).choose

theorem anchoredSpec (hd : 0 < d) (ht : 0 < t) {x : GasTuple s}
    (hx : x ∈ stableDomain d s t) (hc : x ∈ closedTuple d s) :
    let y := anchored hd ht hx hc
    BalanceTrack d t x y ∧
    (∀ f, incomingWeight f d t (packSector s x) = incomingWeight f d 0 (packSector s (y 0))) ∧
    ∀ᵐ r ∂volume.restrict (Ioc 0 t), ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
      attachParticle d (y r) i w n ∈ stableDomain d (s+1) r := by
  obtain ⟨hy,hh,hz⟩ := (anchoredTrack hd ht hx hc).choose_spec
  refine ⟨hy,hz,?_⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [hh,hy.2.2,ae_restrict_mem measurableSet_Ioo] with r hr hp hu
  exact hr.stable hd hp hu.1

def SectorHierarchy (f : GasField) {d : ℝ} (hd : 0 < d) (U : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ t : ℝ, ∀ ht : t ∈ Ioc 0 U, ∀ x : GasTuple s,
    ∀ hx : x ∈ stableDomain d s t, ∀ hc : x ∈ closedTuple d s,
    let y := anchored hd ht.1 hx hc
    SectorLaw f d t x y

theorem CloudWindow.sectorTree (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hU : U ≤ treeWindow) (he : SectorHierarchy f hd U) :
    TreeExpansion (stableDomain d) (incomingSeries f d) d treeRadius treeSlope U := by
  intro s t ht x hx
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t
    refine ⟨fun _ => x,by simp,?_⟩
    simpa [incomingZero] using hw.startTreeCap hp d x
  by_cases hc : x ∈ closedTuple d s
  · let y := anchored hd h0 hx hc
    obtain ⟨htk,hz,ha⟩ := anchoredSpec hd h0 hx hc
    obtain ⟨hm,hy,_⟩ := htk
    have hh : incomingSeries f d s t x = incomingSeries f d s 0 (y 0) +
        ∫ r in Ioc 0 t, ∑ i : Fin s, signedBranch d (incomingSeries f d (s+1) r) (y r) i := by
      by_cases hs : 1 ≤ s
      · exact hw.sumSectorBalance hd (ht.2.trans hU) (anchoredSpec hd h0 hx hc).1 (hz f)
          (he s hs t ⟨h0,ht.2⟩ x hx hc)
      have hz : s = 0 := by omega
      subst s
      simp [hw.emptyIncoming hp hd ht.1,hw.emptyIncoming hp hd (le_refl (0:ℝ))]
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
