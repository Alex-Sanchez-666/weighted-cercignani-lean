import TreeSampling
open MeasureTheory Real Set Filter
namespace P23081
noncomputable section
variable {N : ℕ} {d t : ℝ}

def backwardValid (d : ℝ) (p : Sector N × ℝ) (l : FlightCode N) :=
  ValidCode d p.2 0 p.1.1 (-p.1.2) l

def backwardResult (d : ℝ) (p : Sector N × ℝ) (l : FlightCode N) :=
  turnCloud ⟨N,runCode d p.2 0 p.1.1 (-p.1.2) l⟩

theorem backwardUnique (hd : 0 < d) {p : Sector N × ℝ} {l m : FlightCode N}
    (hl : backwardValid d p l) (hm : backwardValid d p m) :
    backwardResult d p l = backwardResult d p m := by
  unfold backwardResult
  rw [ValidCode.sameEnd hl hm hd]

theorem backwardPath {p : Sector N × ℝ} {l : FlightCode N} (hl : backwardValid d p l) :
    ParticlePath d 0 (backwardResult d p l) p.2 ⟨N,p.1⟩ := by
  have hr := (ValidCode.path hl).reverse p.2
  rw [sub_self,sub_zero,neg_neg] at hr
  exact hr.forget le_rfl

theorem backwardInterior (hd : 0 < d) {p : Sector N × ℝ} {l : FlightCode N}
    (hl : backwardValid d p l) (hx : p.1.1 ∈ allowed d N) :
    backwardResult d p l = rewind d p.2 ⟨N,p.1⟩ := by
  unfold backwardResult
  change _ = turnCloud ⟨N,sectorEvolve d N ((p.1.1,-p.1.2),p.2)⟩
  rw [sectorChosen hd hx hl]

def incomingWeight (f : GasField) (d t : ℝ) (z : Cloud) : ENNReal := by
  classical
  exact if t = 0 then startWeight f d z
    else if h : ∃ l, backwardValid d (z.2,t) l then
      startWeight f d (backwardResult d (z.2,t) h.choose) else 0

theorem incomingCode (hd : 0 < d) (f : GasField) {z : Cloud} {l : FlightCode z.1}
    (hl : backwardValid d (z.2,t) l) :
    incomingWeight f d t z = startWeight f d (backwardResult d (z.2,t) l) := by
  have ht : 0 < t := ValidCode.duration hl
  have hh : ∃ m, backwardValid d (z.2,t) m := ⟨l,hl⟩
  rw [incomingWeight,if_neg ht.ne',dif_pos hh,backwardUnique hd hh.choose_spec hl]
end
end P23081
