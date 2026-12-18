import ZeroIntegrals
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {y : GasTuple s}
def SameVel (x y : GasTuple s) := ∀ i, (x i).2 = (y i).2

theorem SameVel.free (hv : SameVel x y) (t r : ℝ) :
    SameVel (freeTrack t x r) (freeTrack t y r) := hv

theorem SameVel.child (hv : SameVel x y) (d : ℝ) (i : Fin s) (w n : R3) :
    SameVel (attachParticle d x i w n) (attachParticle 0 y i w n) := by
  intro j
  cases j using Fin.cases with
  | zero => simp [attachParticle,hv i]
  | succ j => simp [attachParticle,hv i,hv j]

noncomputable def coupledGap (f : GasField) (d t : ℝ) (x y : GasTuple s) :=
  incomingSeries f d s t x - tupleDensity f t y

noncomputable def gapRow (f : GasField) (d t : ℝ) (x y : GasTuple s) (i : Fin s) :=
  ∫ w : R3, ∫ n, inner ℝ ((x i).2-w) n *
    coupledGap f d t (attachParticle d x i w n) (attachParticle 0 y i w n) ∂surface

theorem CloudWindow.gapBranch (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 T) (hu : t ≤ treeWindow)
    (hc : TraceChildren d t x) (hv : SameVel x y) (i : Fin s) :
    signedBranch d (incomingSeries f d (s+1) t) x i -
      signedBranch 0 (tupleDensity f t) y i = gapRow f d t x y i := by
  have hb := hw.traceBound hp hd
  have hr : t ∈ Icc 0 treeWindow := ⟨ht.1,hu⟩
  change (∫ w, ∫ n, traceFlux (incomingSeries f d) d t x i w n ∂surface) -
    (∫ w, ∫ n, traceFlux (productField f) 0 t y i w n ∂surface) = _
  rw [← integral_sub (hb.velocity hr hc i) (hw.zeroVelocityInt ht y i)]
  apply integral_congr_ae
  filter_upwards [hc i] with w h₁
  rw [← integral_sub (hb.angle hr h₁).1 (hw.zeroAngleInt ht y i w)]
  apply integral_congr_ae
  filter_upwards with n
  simp only [traceFlux,productField,coupledGap,hv i,mul_sub]

theorem CloudWindow.gapLaw (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 T) (hu : t ≤ treeWindow) (hx : x ∈ deepDomain d s t)
    (hc : x ∈ closedTuple d s) (hf : FreeSegment d t x) (hv : SameVel x y) :
    coupledGap f d t x y = coupledGap f d 0 (freeTrack t x 0) (freeTrack t y 0) +
      ∫ r in Ioc 0 t, ∑ i, gapRow f d r (freeTrack t x r) (freeTrack t y r) i := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t; simp [freeTrackEnd]
  obtain ⟨Z,K,hz⟩ := deepTrackExists hd h0 hx hc
  have he := hw.sumSectorBalance hd hu hz.segments.balance (hz.segments.incoming hd h0 f)
    (hz.sectorLaw hd h0 hu hw)
  obtain ⟨hZ,ha⟩ := hf.track hd h0 hz
  have hh := hw.zeroHierarchy ht y
  unfold productField at hh
  unfold coupledGap
  rw [he,hh,hZ,add_sub_add_comm]
  congr 1
  unfold fluxAlong
  rw [← integral_sub ((hw.traceBound hp hd).time hu hz).1 (hw.productPrimitive ht y).int]
  apply integral_congr_ae
  filter_upwards [ha,hz.children,ae_restrict_mem measurableSet_Ioc] with r hr hh' hr'
  rw [← Finset.sum_sub_distrib,hr]
  rw [hr] at hh'
  exact Finset.sum_congr rfl fun i _ => hw.gapBranch hp hd ⟨hr'.1.le,hr'.2.trans ht.2⟩
    (hr'.2.trans hu) hh' (hv.free t r) i
end P23081
