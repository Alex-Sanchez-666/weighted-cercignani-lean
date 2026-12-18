import UntrimFlux
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

theorem SegmentedTrack.timesUnion (hs : SegmentedTrack d t x X L) :
    (⋃ u : L, lineTimes X t u.val) = Ioo 0 t := by
  ext r
  rw [mem_iUnion]
  exact ⟨fun ⟨_,hu⟩ => hu.1,fun h => ⟨⟨_,hs.lines r ⟨h.1.le,h.2.le⟩⟩,h,rfl⟩⟩

theorem SegmentedTrack.timeSum (hs : SegmentedTrack d t x X L) [Fintype L] (g : ℝ → ENNReal) :
    (∑ u : L, ∫⁻ r in lineTimes X t u.val, g r) = ∫⁻ r in Ioc 0 t, g r := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,← hs.timesUnion,
    lintegral_iUnion (fun u : L => lineTimesMeas hs.balance.1 t u.val) _ g,tsum_fintype]
  intro a b hab
  apply disjoint_left.mpr
  intro r ha hb
  exact hab (Subtype.ext (ha.2.symm.trans hb.2))

noncomputable def totalRate (f : GasField) (d t : ℝ) (k : ℕ) (b : Bool) (X : ℝ → GasTuple s) :=
  ∑ i : Fin s, ∫⁻ r in Ioc 0 t, flightRow f d k b X i r

theorem SegmentedTrack.fullFlux (hs : SegmentedTrack d t x X L) (hd : 0 < d)
    (k : ℕ) (f : GasField) (b : Bool) :
    cleanFlux hs hd k f b = (k+1 : ENNReal) * totalRate f d t k b X := by
  letI : Fintype L := hs.finite.fintype
  unfold cleanFlux totalRate
  rw [tsum_fintype,Fintype.sum_prod_type]
  simp only [SegmentedTrack.family,cleanFamily,lineFlux hd hs.balance.1 _ f b hs.balance.2.2,
    Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,hs.timeSum]
  simp
end P23081
