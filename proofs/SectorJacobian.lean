import RouteVolume
open MeasureTheory Set Filter
namespace P23081
noncomputable section
variable {N : ℕ} {d t : ℝ}

def evolveTuple (d t : ℝ) (z : GasTuple N) :=
  zipPhase N (sectorEvolve d N ((packSector N z).2,t))

def rewindTuple (d t : ℝ) (z : GasTuple N) :=
  zipPhase N (rewind d t (packSector N z)).2

theorem unpackMeas (N : ℕ) : Measurable (fun z : GasTuple N => ((fun i => (z i).1),fun i => (z i).2)) := by fun_prop

theorem evolveTupleMeas (d t : ℝ) (N : ℕ) : Measurable (evolveTuple d t (N := N)) :=
  (zipMeas N).comp ((sectorSpec d N).1.comp ((unpackMeas N).prodMk measurable_const))

theorem rewindTupleMeas (d t : ℝ) (N : ℕ) : Measurable (rewindTuple d t (N := N)) := by
  let g := fun z : Sector N => (z.1,-z.2)
  have hg : Measurable g := by unfold g; fun_prop
  have hh := (sectorSpec d N).1.comp ((hg.comp (unpackMeas N)).prodMk
    (measurable_const (a := t)))
  exact (zipMeas N).comp (hg.comp hh)

theorem rewindTupleInv (hd : 0 < d) (ht : 0 ≤ t) (N : ℕ) :
    ∀ᵐ z ∂sample volume N, rewindTuple d t (evolveTuple d t z) = z := by
  filter_upwards [(sectorAEiff hd).mp (evolveLeftInverse hd ht) N] with z hz
  exact (packEmbedding N).injective hz

def routeChart (hd : 0 < d) (t : ℝ) :
    Option (FlightCode N) → VolumeChart (sample (volume : Measure GasState) N)
  | none => unitChart _
  | some l => (undoList hd l).after (freeChart t N)

theorem routeCover (hd : 0 < d) (t : ℝ) (z : GasTuple N) :
    ∃ i, evolveTuple d t z ∈ (routeChart hd t i).dom ∧
      (routeChart hd t i).act (evolveTuple d t z) = z := by
  let p := ((packSector N z).2,t)
  by_cases he : ∃ l, CodeFor d p l
  · obtain ⟨l,⟨_,hl⟩,hr⟩ := (sectorSpec d N).2.1 p he
    obtain ⟨m,hm,hu⟩ := hl.path.chart hd
    have hy : (freeChart t N).act (evolveTuple d t z) =
        intercept t (runCode d t 0 p.1.1 p.1.2 l).1 (runCode d t 0 p.1.1 p.1.2 l).2 := by
      change (freeChart t N).act (zipPhase N (sectorEvolve d N p)) = _
      rw [hr]
      funext k; simp [freeChart,zipPhase,travel,back,intercept,p]
    have hx : intercept 0 p.1.1 p.1.2 = z := by funext k; simp [p,packSector,intercept]
    refine ⟨some m,?_⟩
    simp only [routeChart,VolumeChart.after,mem_inter_iff,mem_preimage,Function.comp_apply,hy]
    exact ⟨⟨mem_univ _,hm⟩,hu.trans hx⟩
  have hx : evolveTuple d t z = z := by
    change zipPhase N (sectorEvolve d N p) = z
    rw [(sectorSpec d N).2.2 _ he]; rfl
  exact ⟨none,mem_univ _,hx⟩

theorem tupleVolumeLe (hd : 0 < d) (ht : 0 ≤ t) (N : ℕ) :
    (sample volume N).map (evolveTuple d t) ≤ sample volume N :=
  chartVolumeBound (routeChart hd t) (evolveTupleMeas d t N) (rewindTupleMeas d t N)
    (rewindTupleInv hd ht N) (routeCover hd t)
end
end P23081
