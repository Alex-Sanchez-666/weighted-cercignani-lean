import FlightTrack
open MeasureTheory Real Set Filter
namespace P23081
variable {d t : ℝ} {s : ℕ}

def incomingDomain (d : ℝ) : TreeDomain :=
  fun s t => {x | t = 0 ∨ ∃ l, backwardValid d ((packSector s x).2,t) l}

theorem incomingDomainMeas (d t : ℝ) (s : ℕ) :
    MeasurableSet (incomingDomain d s t) := by
  have hm (l : FlightCode s) := codeMeas d (T := fun _ : GasTuple s => t) measurable_const
    (s := fun _ => 0) measurable_const (x := fun z => fun i => (z i).1) (by fun_prop)
    (v := fun z => -(fun i : Fin s => (z i).2)) (by fun_prop) l
  apply measurableSet_setOf.mpr
  exact Measurable.or measurable_const (Measurable.exists fun l => (hm l).1)

theorem incomingDomainAE (hd : 0 < d) (ht : 0 ≤ t) (s : ℕ) :
    ∀ᵐ x : GasTuple s, x ∈ permitted d s → x ∈ incomingDomain d s t := by
  rcases ht.eq_or_lt with hh | hh
  · exact Eventually.of_forall fun _ _ => Or.inl hh.symm
  have ha := (turnPreserving d).quasiMeasurePreserving.ae (regularSectorAE hd)
  filter_upwards [(sectorAEiff hd).mp ha s] with x hx
  intro hp
  exact Or.inr (regularCode hd (show turnCloud (packSector s x) ∈ noOverlap d from hp) hx hh)

theorem incomingTrack {x : GasTuple s} (hx : x ∈ incomingDomain d s t) :
    ∃ u : ℝ → GasTuple s, Measurable u ∧
      (∀ r ∈ Icc 0 t, ParticlePath d r (packSector s (u r)) t (packSector s x)) ∧
      ∀ᵐ r ∂volume.restrict (Ioo 0 t), u r ∈ permitted d s := by
  rcases hx with h | ⟨l,hl⟩
  · subst t
    refine ⟨fun _ => x,measurable_const,?_,by simp⟩
    intro r hr
    have hr0 := le_antisymm hr.2 hr.1
    subst r
    simpa using (ParticlePath.flight (d := d) (le_refl (0:ℝ))
      (packSector s x).2.1 (packSector s x).2.2)
  have hh := (ValidCode.path hl).reverse t
  change RegularPath d (t-t) _ _ (t-0) _ (- -((packSector s x).2.2)) at hh
  rw [sub_self,sub_zero,neg_neg] at hh
  obtain ⟨u,hm,_,hu,ha⟩ := hh.track le_rfl
  exact ⟨u,hm,hu,ha⟩
end P23081
