import CleanLabel
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

abbrev FlightLabel (L : Set (GasTuple s)) (k : ℕ) := L × Fin s × Fin (k+1)

def lineTimes (X : ℝ → GasTuple s) (t : ℝ) (u : GasTuple s) :=
  {r | r ∈ Ioo 0 t ∧ toIntercept r (X r) = u}

theorem lineTimesMeas (hx : Measurable X) (t : ℝ) (u : GasTuple s) :
    MeasurableSet (lineTimes X t u) := by
  exact measurableSet_Ioo.inter (measurableSet_eq_fun
    (show Measurable (fun r => toIntercept r (X r)) by unfold toIntercept travel back; fun_prop)
    measurable_const)

variable {L : Set (GasTuple s)}

def linePatch (hx : Measurable X) (t : ℝ) (b : Bool) (l : FlightLabel L k) :
    ContactPatch s k b where
  i := l.2.1
  j := l.2.2
  a := (l.1.val l.2.1).1
  v := (l.1.val l.2.1).2
  D := flightPatch k (lineTimes X t l.1.val) (l.1.val l.2.1).2 b
  valid := flightRegular (lineTimesMeas hx t _) (fun _ h => h.1.1) _ _

def cleanLinePatch (hd : 0 < d) (hx : Measurable X) (t : ℝ) (b : Bool)
    (l : FlightLabel L k) :=
  (linePatch hx t b l).trim d ((linePatch hx t b l).cleanMeas hd hx)

theorem cleanLineTime (hd : 0 < d) (hx : Measurable X) (l : FlightLabel L k)
    {p : GasTuple (k+1)} (hp : p ∈ (cleanLinePatch hd hx t b l).region d) :
    (cleanLinePatch hd hx t b l).clock hd p ∈ lineTimes X t l.1.val := by
  obtain ⟨w,n,y,hh,_⟩ := (cleanLinePatch hd hx t b l).readClock hd hp
  exact hh.1.1

theorem cleanLineTrack (hd : 0 < d) (hx : Measurable X) (t : ℝ) (b : Bool)
    (l : FlightLabel L k) : (cleanLinePatch hd hx t b l).onTrack hd X := by
  intro p hp
  let r := (cleanLinePatch hd hx t b l).clock hd p
  have he : toIntercept r (X r) = l.1.val := (cleanLineTime hd hx l hp).2
  have hh := impactCancel r (X r)
  rw [he] at hh
  change X r l.2.1 = ((l.1.val l.2.1).1 + r • (l.1.val l.2.1).2,(l.1.val l.2.1).2)
  rw [← hh]
  simp [atImpact,travel,back]

theorem cleanLineSingle (hd : 0 < d) (hx : Measurable X) (l : FlightLabel L k)
    {p : GasTuple (k+1)} (hp : p ∈ (cleanLinePatch hd hx t b l).region d) :
    p ∈ (cleanLinePatch hd hx t b l).clean hd X := by
  unfold cleanLinePatch at hp ⊢
  unfold ContactPatch.clean
  simp only [mem_setOf_eq]
  rw [ContactPatch.trimClock _ hd _ hp]
  rw [ContactPatch.regionTrim] at hp
  exact hp.2
end P23081
