import VolumeChart
open MeasureTheory Set Filter
namespace P23081
noncomputable section
variable {N : ℕ} {d t s : ℝ} {x v y w : Fin N → R3}

def undoChart (hd : 0 < d) (p : Fin N × Fin N) :
    VolumeChart (sample (volume : Measure GasState) N) :=
  ⟨goodExit d p.1 p.2,undoHit d p.1 p.2,goodExitMeas _ _ _,undoMeas _ _ _,fun _ => undoVolume hd⟩

def undoList (hd : 0 < d) : FlightCode N → VolumeChart (sample (volume : Measure GasState) N)
  | [] => unitChart _
  | p::l => (undoChart hd p).after (undoList hd l)

theorem undoAppend (hd : 0 < d) (l m : FlightCode N) (a b c : GasTuple N)
    (ha : a ∈ (undoList hd m).dom) (hb : (undoList hd m).act a = b)
    (hc : b ∈ (undoList hd l).dom) (he : (undoList hd l).act b = c) :
    a ∈ (undoList hd (l++m)).dom ∧ (undoList hd (l++m)).act a = c := by
  induction l generalizing c with
  | nil =>
    change b = c at he
    exact ⟨ha,hb.trans he⟩
  | cons p l ih =>
    obtain ⟨hs,ht⟩ := ih _ hc.1 rfl
    simp only [List.cons_append,undoList,VolumeChart.after,mem_inter_iff,mem_preimage,Function.comp_apply,ht]
    exact ⟨⟨hs,hc.2⟩,he⟩

theorem RegularPath.chart (h : RegularPath d s x v t y w) (hd : 0 < d) :
    ∃ l : FlightCode N, intercept t y w ∈ (undoList hd l).dom ∧
      (undoList hd l).act (intercept t y w) = intercept s x v := by
  induction h with
  | flight x v hs => exact ⟨[],mem_univ _,interceptDrift _ _ _ _⟩
  | @hit t x v w i j n hb =>
    exact ⟨[(i,j)],⟨mem_univ _,hb.good hd t⟩,hb.undo hd t⟩
  | trans _ _ ha hb =>
    obtain ⟨l,hl,he⟩ := ha
    obtain ⟨m,hm,hf⟩ := hb
    exact ⟨l++m,undoAppend hd l m _ _ _ hm hf hl he⟩

def freeChart (t : ℝ) (N : ℕ) : VolumeChart (sample (volume : Measure GasState) N) where
  dom := univ
  act z := fun k => travel t 0 (z k)
  setMeas := MeasurableSet.univ
  meas := by apply measurable_pi_lambda; intro k; exact (travelMeas _ _).comp (measurable_pi_apply k)
  bound S _ := by
    let μ := sample (volume : Measure GasState) N
    let g := fun (z : GasTuple N) k => travel 0 t (z k)
    have hg : MeasurePreserving g μ μ :=
      measurePreserving_pi (fun _ : Fin N => volume) (fun _ => volume)
        (f := fun _ => travel 0 t) (fun _ => travelPreserving 0 t)
    have he := hg.measure_preimage (measurableSet_toMeasurable μ S).nullMeasurableSet
    refine le_trans (measure_mono ?_) (he.trans (measure_toMeasurable S)).le
    rintro z ⟨u,hu,rfl⟩
    apply subset_toMeasurable
    change g (fun k => travel t 0 (u k)) ∈ S
    simpa [g,travel,back] using hu
end
end P23081
