import FlightLabels
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {L : Set (GasTuple s)}

theorem flightLabelUnique (hd : 0 < d) (hx : Measurable X) (t : ℝ) (b : Bool)
    (l m : FlightLabel L k) (p : GasTuple (k+1))
    (hl : p ∈ (cleanLinePatch hd hx t b l).region d)
    (hm : p ∈ (cleanLinePatch hd hx t b m).region d)
    (he : (cleanLinePatch hd hx t b l).clock hd p = (cleanLinePatch hd hx t b m).clock hd p) :
    l = m := by
  have ha := (cleanLineTime hd hx l hl).2
  rw [he] at ha
  have hb := (cleanLineTime hd hx m hm).2
  obtain ⟨hi,hj⟩ := contactLabels (cleanLineTrack hd hx t b m) hm he (cleanLineSingle hd hx l hl)
  exact Prod.ext (Subtype.ext (ha.symm.trans hb)) (Prod.ext hi.symm hj.symm)

def cleanFamily (hd : 0 < d) (hx : Measurable X) (t : ℝ) (b : Bool) (L : Set (GasTuple s))
    (k : ℕ) : PatchFamily (FlightLabel L k) k hd X t b where
  patch := cleanLinePatch hd hx t b
  track := cleanLineTrack hd hx t b
  inside l _ hp := (cleanLineTime hd hx l hp).1
  unique := flightLabelUnique hd hx t b

theorem cleanLineMember (hd : 0 < d) (hx : Measurable X) (t : ℝ) (b : Bool)
    (l : FlightLabel L k) {r : ℝ} {w n : R3} {y : GasTuple k}
    (hr : r ∈ lineTimes X t l.1.val) (hn : ‖n‖ = 1)
    (hv : hitSign b (inner ℝ ((l.1.val l.2.1).2-w) n))
    {p : GasTuple (k+1)} (he : p = impactMap (l.1.val l.2.1).1 (l.1.val l.2.1).2 d l.2.2 (y,w,r,n))
    (hs : singleContact d (joinedLine X r p) (obsIndex (k+1) l.2.1) (hidIndex s l.2.2)) :
    p ∈ (cleanLinePatch hd hx t b l).region d ∧ (cleanLinePatch hd hx t b l).clock hd p = r := by
  let U := linePatch hx t b l
  have hu : (y,w,r,n) ∈ U.D := ⟨hr,hn,hv⟩
  have hc : U.clock hd p = r := by rw [he]; exact (U.hasClock hd).choose_spec.2 _ hu
  have hp : p ∈ (cleanLinePatch hd hx t b l).region d := by
    change p ∈ (U.trim d (U.cleanMeas hd hx)).region d
    rw [U.regionTrim,U.regionImage]
    refine ⟨⟨_,hu,he.symm⟩,?_⟩
    unfold ContactPatch.clean
    simp only [mem_setOf_eq,hc]
    exact hs
  exact ⟨hp,(U.trimClock hd (U.cleanMeas hd hx) hp).trans hc⟩
end P23081
