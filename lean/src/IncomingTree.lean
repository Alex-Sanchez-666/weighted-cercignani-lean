import IncomingSupport
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t U : ℝ} {f : GasField} {s : ℕ}

def fluxDomain (d : ℝ) : TreeDomain := fun s t => incomingDomain d s t ∪ (closedTuple d s)ᶜ

theorem fluxDomainAE (hd : 0 < d) (ht : 0 ≤ t) (s : ℕ) :
    ∀ᵐ x, x ∈ fluxDomain d s t := by
  filter_upwards [incomingDomainAE hd ht s,(sectorAEiff hd).mp (offContactAE hd) s] with x hx hu
  by_cases hc : x ∈ closedTuple d s
  · exact Or.inl (hx (fun i j hij => lt_of_le_of_ne (hc i j hij) (hu i j hij).symm))
  exact Or.inr hc

theorem attachClosedSub (x : GasTuple s) (i : Fin s) (w n : R3)
    (hx : attachParticle d x i w n ∈ closedTuple d (s+1)) : x ∈ closedTuple d s := by
  intro j k hj
  have hh := hx (Fin.succ j) (Fin.succ k) (Fin.succ_injective _ |>.ne hj)
  simp only [packSector,attachParticle,Fin.cons_succ] at hh
  exact hh

def IncomingBalance (f : GasField) (d U : ℝ) : Prop :=
  ∀ s t, t ∈ Ioc 0 U → ∀ x ∈ incomingDomain d s t, ∃ y : ℝ → GasTuple s, Measurable y ∧
    (∀ r ∈ Icc 0 t, ParticlePath d r (packSector s (y r)) t (packSector s x)) ∧
    (∀ᵐ r ∂volume.restrict (Ioc 0 t), ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
      attachParticle d (y r) i w n ∈ fluxDomain d (s+1) r) ∧
    incomingSeries f d s t x = incomingSeries f d s 0 (y 0) +
      ∫ r in Ioc 0 t, ∑ i : Fin s, signedBranch d (incomingSeries f d (s+1) r) (y r) i

theorem CloudWindow.incomingTree (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hU : U ≤ treeWindow) (he : IncomingBalance f d U) :
    TreeExpansion (fluxDomain d) (incomingSeries f d) d treeRadius treeSlope U := by
  intro s t ht x hx
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t
    refine ⟨fun _ => x,by simp,?_⟩
    simpa [incomingZero] using hw.startTreeCap hp d x
  rcases hx with hx|hx
  · obtain ⟨y,hm,hy,ha,hh⟩ := he s t ⟨h0,ht.2⟩ x hx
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
    Eventually.of_forall fun n => Or.inr (mt (attachClosedSub x i w n) hx)⟩,?_⟩
  rw [incomingOverlap hd f t hx,abs_zero]
  exact add_nonneg (treeCapNonneg (zero_le_one.trans treeRadiusOne) _ _ _ _)
    (integral_nonneg fun r => Finset.sum_nonneg fun i _ => integral_nonneg fun w =>
      integral_nonneg fun n => mul_nonneg (abs_nonneg _) (abs_nonneg _))
end P23081
