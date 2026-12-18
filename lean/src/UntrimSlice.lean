import TraceIsolated
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

theorem lineAtTime {u : GasTuple s} (hr : r ∈ lineTimes X t u) (i : Fin s) :
    X r i = ((u i).1 + r • (u i).2,(u i).2) := by
  rw [← hr.2]
  simp [toIntercept,travel,back]

theorem cleanSlice (hd : 0 < d) (hx : Measurable X) (l : FlightLabel L k) (f : GasField)
    (hp : X r ∈ permitted d s) (hn : cleanNormal d (X r) l.2.1 w n) :
    (∫⁻ y : GasTuple k, if (toIntercept r y,w,r,n) ∈ (cleanLinePatch hd hx t b l).D then
      partnerTrace f d r (X r) l.2.1 w n l.2.2 y else 0) =
    ∫⁻ y : GasTuple k, if (toIntercept r y,w,r,n) ∈ (linePatch hx t b l).D then
      partnerTrace f d r (X r) l.2.1 w n l.2.2 y else 0 := by
  apply lintegral_congr_ae
  filter_upwards [partnerIsolated hd hp hn l.2.2 f r] with y hy
  by_cases hz : partnerTrace f d r (X r) l.2.1 w n l.2.2 y = 0
  · simp [hz]
  by_cases hu : (toIntercept r y,w,r,n) ∈ (linePatch hx t b l).D
  · have hr : r ∈ lineTimes X t l.1.val := hu.1
    let U := linePatch hx t b l
    let p := impactMap U.a U.v d U.j (toIntercept r y,w,r,n)
    have hc : U.clock hd p = r := (U.hasClock hd).choose_spec.2 _ hu
    have hs : p ∈ U.clean hd X := by
      change singleContact d (joinedLine X (U.clock hd p) p) (obsIndex (k+1) U.i) (hidIndex s U.j)
      rw [hc,joinedLine]
      have ha : (X r U.i).1 = U.a + r • U.v := congrArg Prod.fst (lineAtTime hr l.2.1)
      unfold p
      rw [impactState U.j y ha]
      exact hy hz
    rw [if_pos hu,if_pos (show (toIntercept r y,w,r,n) ∈ (cleanLinePatch hd hx t b l).D from ⟨hu,hs⟩)]
  rw [if_neg hu,if_neg (show (toIntercept r y,w,r,n) ∉ (cleanLinePatch hd hx t b l).D from
    fun h => hu h.1)]
end P23081
