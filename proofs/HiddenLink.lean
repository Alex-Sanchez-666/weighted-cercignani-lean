import ChartImage
open MeasureTheory Set
namespace P23081
variable {N : ℕ} {d : ℝ}

def flipLine (z : GasTuple N) : GasTuple N := fun i => ((z i).1,-(z i).2)

theorem flipLineInv (z : GasTuple N) : flipLine (flipLine z) = z := by
  funext i
  simp [flipLine]

theorem flipLineVolume (N : ℕ) :
    MeasurePreserving (flipLine (N := N)) volume volume := by
  have hn : MeasurePreserving (fun x : R3 => -x) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  exact measurePreserving_pi (fun _ : Fin N => volume) (fun _ => volume)
    (f := fun _ => Prod.map id (fun x : R3 => -x)) (fun _ => (MeasurePreserving.id _).prod hn)

noncomputable def flipChart (N : ℕ) : VolumeChart (volume : Measure (GasTuple N)) where
  dom := univ
  act := flipLine
  setMeas := MeasurableSet.univ
  meas := (flipLineVolume N).measurable
  bound S _ := by
    have he := (flipLineVolume N).measure_preimage
      (measurableSet_toMeasurable volume S).nullMeasurableSet
    refine le_trans (measure_mono ?_) (he.trans (measure_toMeasurable S)).le
    rintro _ ⟨x,hx,rfl⟩
    exact subset_toMeasurable _ _ (by simpa only [flipLineInv] using hx)

theorem flipIntercept (s : ℝ) (x v : Fin N → R3) :
    intercept (0-s) x (-v) = flipLine (intercept s x v) := by
  funext i
  simp [intercept,flipLine]

def hiddenLink (d : ℝ) (p q : GasTuple N) : Prop :=
  ∃ s t x v y w, RegularPath d s x v t y w ∧
    p = intercept s x v ∧ q = intercept t y w

variable {p q : GasTuple N}

theorem hiddenLink.reverse (h : hiddenLink d p q) :
    hiddenLink d (flipLine q) (flipLine p) := by
  obtain ⟨s,t,x,v,y,w,hr,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,hr.reverse 0,(flipIntercept _ _ _).symm,(flipIntercept _ _ _).symm⟩

theorem hiddenLink.chart (h : hiddenLink d p q) (hd : 0 < d) :
    ∃ l : FlightCode N, q ∈ (undoList hd l).dom ∧ (undoList hd l).act q = p := by
  obtain ⟨s,t,x,v,y,w,hr,rfl,rfl⟩ := h
  exact hr.chart hd

noncomputable def forwardList (hd : 0 < d) (l : FlightCode N) :
    VolumeChart (volume : Measure (GasTuple N)) :=
  (flipChart N).after ((undoList hd l).after (flipChart N))

theorem hiddenLink.forward (h : hiddenLink d p q) (hd : 0 < d) :
    ∃ l : FlightCode N, p ∈ (forwardList hd l).dom ∧ (forwardList hd l).act p = q := by
  obtain ⟨l,hl,he⟩ := h.reverse.chart hd
  refine ⟨l,⟨⟨mem_univ _,hl⟩,mem_univ _⟩,?_⟩
  change flipLine ((undoList hd l).act (flipLine p)) = q
  rw [he,flipLineInv]
end P23081
