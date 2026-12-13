import TransportNull
open MeasureTheory Set Filter
namespace P23081
variable {N : ℕ} {d t s : ℝ} {x y v w : Fin N → R3}

theorem RegularPath.closedEnd (h : RegularPath d s x v t y w) (hd : 0 < d) : ClosedGas d y := by
  induction h with
  | flight _ _ ht hs => exact hs _ ⟨sub_nonneg.mpr ht,le_rfl⟩
  | hit hb =>
    intro i j hij
    rcases hb.outgoing hd i j hij with hl | ⟨he,_⟩
    · exact hl.le
    exact he.le
  | trans _ _ _ hh => exact hh

theorem interiorEndpoint (hd : 0 < d) (t : ℝ) :
    ∀ᵐ z ∂sectorVolume d, ∀ y w, RegularPath d 0 z.2.1 z.2.2 t y w → y ∈ allowed d z.1 := by
  filter_upwards [endpointAE hd t (offContactAE hd)] with z hz
  intro y w h i j hij
  exact lt_of_le_of_ne (h.closedEnd hd i j hij) (hz y w h i j hij).symm

theorem CloudWindow.interiorFlight {h : R3 → ℝ} {e T A B : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (hd : 0 < d) (ht : 0 < t) :
    ∀ᵐ z ∂initialEnsemble h e d, ∃ y w : Fin z.1 → R3, y ∈ allowed d z.1 ∧
      RegularPath d 0 z.2.1 z.2.2 t y w ∧
      RegularPath d 0 y (-w) t z.2.1 (-z.2.2) ∧ ParticlePath d 0 z t ⟨z.1,y,w⟩ := by
  filter_upwards [hw.globalFlights hp hd,(hw.initialVolumeAC hp d).ae_le
    (interiorEndpoint hd t)] with z hz he
  obtain ⟨y,w,hr,hb,ha⟩ := hz.2 t ht
  exact ⟨y,w,he y w hr,hr,hb,ha⟩
end P23081
