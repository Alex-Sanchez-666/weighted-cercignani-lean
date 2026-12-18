import SpatialIteration
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}

theorem CloudWindow.spatialStart (hw : CloudWindow h T e A B f)
    (hb : ∀ v, perturb h e v ≤ l) (x : GasTuple s) :
    tupleDensity f 0 x ≤ spatialBase l 0 x := by
  have hz := left_mem_Icc.mpr hw.time.pos.le
  have hh (z : GasState) : gasSection f 0 z ≤ l * gasSection freeCloud 0 z := by
    simp only [gasSection,hw.atZero,freeCloud,zero_smul,sub_zero]
    rw [mul_comm l]
    exact mul_le_mul_of_nonneg_left (hb _) (mul_pos (Mpos _) (Mpos _)).le
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    spatialBase,tupleDensity] using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => (show 0 ≤ gasSection f 0 (x i) from hw.mild.nonneg 0 hz _ _)) (fun i _ => hh (x i))

theorem CloudWindow.spatialIncomingStep (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hl : 0 ≤ l) (hb : ∀ v, perturb h e v ≤ l) :
    SpatialStep (deepDomain d) (incomingSeries f d) d l spatialWindow := by
  have h₀ {m} (z : GasTuple m) : |incomingSeries f d m 0 z| ≤ spatialBase l 0 z := by
    rw [incomingZero,abs_of_nonneg (show 0 ≤ contactSeries f d m 0 z from ENNReal.toReal_nonneg)]
    exact (hw.startPointwise hp d z).trans (hw.spatialStart hb z)
  intro s t ht x hx
  rcases ht.1.eq_or_lt with h0|h0
  · subst t; exact Or.inl (h₀ x)
  by_cases hc : x ∈ closedTuple d s
  · obtain ⟨Y,K,hy⟩ := deepTrackExists hd h0 hx hc
    have ht' := ht.2.trans windowShort
    have he := hw.sumSectorBalance hd ht' hy.segments.balance (hy.segments.incoming hd h0 f)
      (hy.sectorLaw hd h0 ht' hw)
    have hh (r) (hr : r ∈ Icc 0 t) : spatialBase l r (Y r) ≤ spatialBase l t x :=
      mul_le_mul_of_nonneg_left (freeTuplePath hd.le (hy.segments.balance.2.1 r hr)) (pow_nonneg hl _)
    refine Or.inr ⟨Y,?_,?_⟩
    · rw [he]
      exact (abs_add_le _ _).trans (add_le_add ((h₀ _).trans (hh 0 (left_mem_Icc.mpr ht.1))) le_rfl)
    filter_upwards [hy.children,ae_restrict_mem measurableSet_Ioc] with r ha hu
    have hr : r ∈ Icc 0 t := ⟨hu.1.le,hu.2⟩
    exact ⟨(hy.segments.balance.2.1 r hr).kinetic.symm,hh r hr,ha⟩
  rw [incomingOverlap hd f t hc,abs_zero]
  exact Or.inl (spatialNonneg hl _ _)

theorem CloudWindow.spatialIncoming (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hl : l ∈ Icc 0 (3/2:ℝ)) (hb : ∀ v, perturb h e v ≤ l)
    (ht : t ∈ Icc 0 spatialWindow) (hx : x ∈ deepDomain d s t) :
    |incomingSeries f d s t x| ≤ growing (spatialBase l t x) (treeEnergy x) t := by
  refine (hw.spatialIncomingStep hp hd hl.1 hb).limit hd.le hl le_rfl ?_ ht hx
  intro m r hr z hz
  refine ((hw.traceBound hp hd).bound m r ⟨hr.1,hr.2.trans windowShort⟩ z hz).trans ?_
  simp only [one_mul,treeCap]
  apply mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans treeRadiusOne) radiusIncrease _)
    _ (exp_pos _).le (pow_nonneg (zero_le_one.trans spatialRadiusOne) _)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (treeEnergyNonneg _)
  unfold decay
  linarith [mul_le_mul_of_nonneg_right slopeIncrease hr.1]

theorem CloudWindow.spatialPhysical (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hl : l ∈ Icc 0 (3/2:ℝ)) (hb : ∀ v, perturb h e v ≤ l)
    (ht : t ∈ Icc 0 spatialWindow) (s : ℕ) :
    ∀ᵐ x : GasTuple s, |physicalSeries f d t x| ≤ growing (spatialBase l t x) (treeEnergy x) t := by
  filter_upwards [deepDomainAE hd ht.1 s,incomingSeriesAE hd ht.1 f s] with x hx he
  rw [← he]
  exact hw.spatialIncoming hp hd hl hb ht hx
end P23081
