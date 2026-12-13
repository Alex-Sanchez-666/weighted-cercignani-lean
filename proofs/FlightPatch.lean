import ImpactState
open MeasureTheory Real Set
open scoped Classical
namespace P23081
variable {k : ℕ} {b : Bool} {d : ℝ}

def hitSign (b : Bool) (c : ℝ) : Prop := if b then 0 < c else c < 0

def flightPatch (k : ℕ) (I : Set ℝ) (v : R3) (b : Bool) : Set (ImpactData k) :=
  {p | p.2.2.1 ∈ I ∧ ‖p.2.2.2‖ = 1 ∧ hitSign b (inner ℝ (v-p.2.1) p.2.2.2)}

theorem flightRegular {I : Set ℝ} (hm : MeasurableSet I) (hi : I ⊆ Ioi 0)
    (v : R3) (b : Bool) : ImpactPatch v b (flightPatch k I v b) := by
  constructor
  · apply MeasurableSet.inter (hm.preimage measurable_snd.snd.fst)
    apply MeasurableSet.inter (measurableSet_eq_fun measurable_snd.snd.snd.norm measurable_const)
    cases b <;> simp only [hitSign,Bool.false_eq_true,if_false,if_true] <;>
      apply measurableSet_lt <;> fun_prop
  · exact fun _ _ _ _ h _ _ => h.2.2
  exact fun _ _ _ _ h => ⟨hi h.1,h.2.1⟩

theorem flightSlice {s : ℕ} (hd : 0 < d) (f : GasField) (x : GasTuple s) (i : Fin s)
    (j : Fin (k+1)) (I : Set ℝ) (r : ℝ) (w v n : R3) (hn : ‖n‖ = 1) (b : Bool) :
    (∫⁻ y : GasTuple k, if (toIntercept r y,w,r,n) ∈ flightPatch k I v b then
      partnerTrace f d r x i w n j y else 0) =
      if r ∈ I ∧ hitSign b (inner ℝ (v-w) n) then
        sliceMass (incomingWeight f d r) k (attachParticle d x i w n) else 0 := by
  by_cases hh : r ∈ I ∧ hitSign b (inner ℝ (v-w) n)
  · simp only [flightPatch,mem_setOf_eq,hn,true_and,hh,if_true]
    exact partnerSlice (incomingSymmetric hd f r) (parentAtHit x i w n) j (partnerAtHit d x i w n)
  simp [flightPatch,hn,hh]
end P23081
