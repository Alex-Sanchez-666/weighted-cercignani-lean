import EmptyFlux
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t U : ℝ} {f : GasField} {s : ℕ}

def BalanceTrack (d t : ℝ) (x : GasTuple s) (y : ℝ → GasTuple s) : Prop :=
  Measurable y ∧
  (∀ r ∈ Icc 0 t, ParticlePath d r (packSector s (y r)) t (packSector s x)) ∧
  ∀ᵐ r ∂volume.restrict (Ioo 0 t), y r ∈ permitted d s

theorem balanceTrackExists {x : GasTuple s} (hx : x ∈ incomingDomain d s t) :
    ∃ y, BalanceTrack d t x y := incomingTrack hx

theorem BalanceTrack.attach {x : GasTuple s} {y : ℝ → GasTuple s} (hy : BalanceTrack d t x y)
    (hd : 0 < d)
    (hs : 2 ≤ s → ∀ᵐ r ∂volume.restrict (Ioo 0 t), safeAttachments d r (y r)) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 t), ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
      attachParticle d (y r) i w n ∈ fluxDomain d (s+1) r := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hh : ∀ᵐ r ∂volume.restrict (Ioo 0 t), safeAttachments d r (y r) := by
    by_cases hk : 2 ≤ s
    · exact hs hk
    exact Eventually.of_forall fun _ hk' => False.elim (hk hk')
  filter_upwards [hy.2.2,hh,ae_restrict_mem measurableSet_Ioo] with r hr ha ht
  exact ha.domain hd ht.1 hr

def TrackFlux (f : GasField) (d U : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ t ∈ Ioc 0 U, ∀ x ∈ incomingDomain d s t,
    ∃ y, BalanceTrack d t x y ∧
    (2 ≤ s → ∀ᵐ r ∂volume.restrict (Ioo 0 t), safeAttachments d r (y r)) ∧
    incomingSeries f d s t x = incomingSeries f d s 0 (y 0) +
      ∫ r in Ioc 0 t, ∑ i : Fin s, signedBranch d (incomingSeries f d (s+1) r) (y r) i

theorem CloudWindow.balanceOfTrack (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (he : TrackFlux f d U) : IncomingBalance f d U := by
  intro s t ht x hx
  by_cases hs : 1 ≤ s
  · obtain ⟨y,hy,ha,hb⟩ := he s hs t ht x hx
    exact ⟨y,hy.1,hy.2.1,hy.attach hd ha,hb⟩
  have hz : s = 0 := by omega
  subst s
  obtain ⟨y,hy⟩ := balanceTrackExists hx
  refine ⟨y,hy.1,hy.2.1,hy.attach hd (by norm_num),?_⟩
  simp [hw.emptyIncoming hp hd ht.1.le,hw.emptyIncoming hp hd (le_refl (0:ℝ))]
end P23081
