import InteriorEndpoint
open MeasureTheory Real Set Filter
namespace P23081
noncomputable section
abbrev FlightCode (N : ℕ) := List (Fin N × Fin N)
variable {N : ℕ} {s t T d : ℝ} {x v w : Fin N → R3} {i j : Fin N} {n : R3}

def nextTime (d s : ℝ) (x v : Fin N → R3) (p : Fin N × Fin N) :=
  -exitRoot d p.1 p.2 (intercept (-s) x (-v))

def nextPos (d s : ℝ) (x v : Fin N → R3) (p : Fin N × Fin N) :=
  drift x v (nextTime d s x v p-s)

def nextNormal (d s : ℝ) (x v : Fin N → R3) (p : Fin N × Fin N) :=
  d⁻¹ • (nextPos d s x v p p.1-nextPos d s x v p p.2)

def nextVel (d s : ℝ) (x v : Fin N → R3) (p : Fin N × Fin N) :=
  bounce v p.1 p.2 (nextNormal d s x v p)

def ClearLeg (d s t : ℝ) (x v : Fin N → R3) : Prop :=
  s < t ∧ ∀ u ∈ Ioo 0 (t-s), drift x v u ∈ allowed d N

def ValidCode (d T : ℝ) : ℝ → (Fin N → R3) → (Fin N → R3) → FlightCode N → Prop
  | s,x,v,[] => ClearLeg d s T x v
  | s,x,v,p::l => ClearLeg d s (nextTime d s x v p) x v ∧
    BinaryHit d (nextPos d s x v p) v (nextVel d s x v p) p.1 p.2 (nextNormal d s x v p) ∧
    ValidCode d T (nextTime d s x v p) (nextPos d s x v p) (nextVel d s x v p) l

def runCode (d T : ℝ) : ℝ → (Fin N → R3) → (Fin N → R3) → FlightCode N → Sector N
  | s,x,v,[] => (drift x v (T-s),v)
  | s,x,v,p::l => runCode d T (nextTime d s x v p) (nextPos d s x v p) (nextVel d s x v p) l

theorem ClearLeg.path (h : ClearLeg d s t x v) :
    RegularPath d s x v t (drift x v (t-s)) v :=
  .flight _ _ h.1.le (flightClosure (sub_pos.mpr h.1) h.2) h.2

theorem ValidCode.path {l : FlightCode N} (h : ValidCode d T s x v l) :
    RegularPath d s x v T (runCode d T s x v l).1 (runCode d T s x v l).2 := by
  induction l generalizing s x v with
  | nil => rw [ValidCode] at h; exact h.path
  | cons p l ih =>
    rw [ValidCode] at h
    exact .trans (.trans h.1.path (.hit h.2.1)) (ih h.2.2)

theorem BinaryHit.predict (h : BinaryHit d (drift x v (t-s)) v w i j n) (hd : 0 < d) :
    nextTime d s x v (i,j) = t ∧ nextPos d s x v (i,j) = drift x v (t-s) ∧
    nextNormal d s x v (i,j) = n ∧ nextVel d s x v (i,j) = w := by
  have he := (h.reverse.exit hd (-t)).2
  have hx : intercept (-t) (drift x v (t-s)) (-v) = intercept (-s) x (-v) := by
    funext k; apply Prod.ext
    · simp only [intercept,drift,Pi.neg_apply]; module
    rfl
  rw [hx] at he
  have ht : nextTime d s x v (i,j) = t := by simp [nextTime,he]
  have hy : nextPos d s x v (i,j) = drift x v (t-s) := by rw [nextPos,ht]
  have hn : nextNormal d s x v (i,j) = n := by
    simp only [nextNormal,hy,h.2.2.1,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  exact ⟨ht,hy,hn,by rw [nextVel,hn]; exact h.determined.symm⟩
end
end P23081
