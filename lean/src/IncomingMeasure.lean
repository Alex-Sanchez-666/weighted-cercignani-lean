import IncomingCode
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}

theorem CloudWindow.incomingMeas (hw : CloudWindow h T e A B f) (hd : 0 < d) (N : ℕ) :
    Measurable (fun p : Sector N × ℝ => incomingWeight f d p.2 ⟨N,p.1⟩) := by
  have hm (l : FlightCode N) := codeMeas d (T := fun p : Sector N × ℝ => p.2) measurable_snd
    (s := fun _ => 0) measurable_const (x := fun p => p.1.1) measurable_fst.fst
    (v := fun p => -p.1.2) measurable_fst.snd.neg l
  obtain ⟨H,hH,hyes,hno⟩ := selectMeas (backwardValid (N := N) d)
    (fun p l => startWeight f d (backwardResult d p l)) (fun _ => (0 : ENNReal))
    (fun l => (hm l).1) (fun l => (hw.startMeas d).comp
      (turnMeas.comp ((sectorMeas N).comp (hm l).2))) measurable_const
  have he : (fun p : Sector N × ℝ => incomingWeight f d p.2 ⟨N,p.1⟩) =
      (fun p => if p.2 = 0 then startWeight f d ⟨N,p.1⟩ else H p) := by
    funext p
    by_cases ht : p.2 = 0
    · simp [ht,incomingWeight]
    rw [if_neg ht]
    by_cases hp : ∃ l, backwardValid d p l
    · obtain ⟨l,hl,hh⟩ := hyes p hp
      exact (incomingCode hd f (z := ⟨N,p.1⟩) (t := p.2) hl).trans hh.symm
    rw [hno p hp]
    exact (if_neg ht).trans (dif_neg hp)
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((hw.startMeas d).comp ((sectorMeas N).comp measurable_fst)) hH

theorem incomingAgrees (hd : 0 < d) (ht : 0 ≤ t) (f : GasField) :
    incomingWeight f d t =ᵐ[sectorVolume d] movingWeight f d t := by
  rcases ht.eq_or_lt with h₀|ht
  · subst t
    exact Eventually.of_forall fun z => by simp [incomingWeight,movingWeight,rewind,evolveZero,turnTwice]
  filter_upwards [(turnPreserving d).quasiMeasurePreserving.ae (regularSectorAE hd),
    offContactAE hd] with z hr hz
  by_cases hx : z ∈ noOverlap d
  · obtain ⟨l,hl⟩ := regularCode hd (show turnCloud z ∈ noOverlap d from hx) hr ht
    have hv : backwardValid d (z.2,t) l := hl
    rw [incomingCode hd f hv,backwardInterior hd hv hx]
    rfl
  have hn : ¬ ∃ l, backwardValid d (z.2,t) l := by
    rintro ⟨l,hl⟩
    have hh := (ValidCode.path hl).reverse t
    exact hx (fun i j hij => lt_of_le_of_ne (hh.closedEnd hd i j hij) (hz i j hij).symm)
  simp [incomingWeight,ht.ne',hn,movingWeight,rewindOutside hx,startWeight,hx]
end P23081
