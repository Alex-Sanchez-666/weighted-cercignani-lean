import MixedTransport
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {d r t : ℝ} {x x' : GasTuple s} {i i' : Fin s} {w n w' n' : R3}
    {j j' : Fin (k+1)} {y y' : GasTuple k}

theorem mixedTerminal (hv : inner ℝ ((x i).2-w) n < 0) (f : GasField) :
    partnerTrace f d r x i w n j y =
      incomingWeight f d r (packSector _ (mixedState d x i w n j y)) := by
  rw [← mixedUnchanged hv]
  rfl

theorem mixedCancel (hd : 0 < d) (hr : 0 < r) (hn : ‖n‖ = 1)
    (hv : 0 < inner ℝ ((x i).2-w) n)
    (hs : singleContact d (mixedState d x i w n j y) (obsIndex (k+1) i) (hidIndex s j))
    (hv' : inner ℝ ((x' i').2-w') n' < 0)
    (h : phaseRoute d r (mixedState d x i w n j y) t (mixedState d x' i' w' n' j' y'))
    (f : GasField) :
    partnerTrace f d t x' i' w' n' j' y' = partnerTrace f d r x i w n j y := by
  rw [mixedTerminal hv']
  exact mixedTransport hd hr hn hv hs h f

theorem impactTraceCancel (hd : 0 < d) (hr : 0 < r) (hn : ‖n‖ = 1)
    {X : ℝ → GasTuple s} (hv : 0 < inner ℝ ((X r i).2-w) n)
    (hs : singleContact d (mixedState d (X r) i w n j y) (obsIndex (k+1) i) (hidIndex s j))
    (hv' : inner ℝ ((X t i').2-w') n' < 0)
    (h : phaseRoute d r (mixedState d (X r) i w n j y) t (mixedState d (X t) i' w' n' j' y'))
    (f : GasField) :
    impactTrace f d X i' (toIntercept t y',w',t,n') =
      impactTrace f d X i (toIntercept r y,w,r,n) := by
  rw [impactTraceEq hd f X i' j',impactTraceEq hd f X i j]
  exact mixedCancel hd hr hn hv hs hv' h f

theorem mixedFromZero (hd : 0 < d) (hv : inner ℝ ((x i).2-w) n < 0)
    {z : GasTuple (k+1+s)} (h : phaseRoute d 0 z r (mixedState d x i w n j y))
    (f : GasField) :
    partnerTrace f d r x i w n j y = startWeight f d (packSector _ z) := by
  rw [mixedTerminal hv]
  exact Route.incoming h hd f
end P23081
