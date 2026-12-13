import AdvanceGas
open MeasureTheory Real Set Filter
namespace P23081

structure GasFrame (N : ℕ) where
  time : ℝ
  pos : Fin N → R3
  vel : Fin N → R3

variable {N : ℕ} {d T : ℝ} {a b : GasFrame N}

def CollisionStep (d : ℝ) (a b : GasFrame N) : Prop :=
  a.time < b.time ∧ b.pos = drift a.pos a.vel (b.time-a.time) ∧
  (∀ u ∈ Ioo 0 (b.time-a.time), drift a.pos a.vel u ∈ allowed d N) ∧
  ∃ i j n, BinaryHit d b.pos a.vel b.vel i j n

theorem CollisionStep.path (h : CollisionStep d a b) :
    RegularPath d a.time a.pos a.vel b.time b.pos b.vel := by
  obtain ⟨ht,hx,hc,i,j,n,hh⟩ := h
  refine .trans ?_ (.hit hh)
  rw [hx]
  exact .flight _ _ ht.le (flightClosure (sub_pos.mpr ht) hc) hc

def StopsAt (d T : ℝ) (a : GasFrame N) : Prop :=
  ∃ t ∈ Ioc a.time T, ∃ y w, RegularPath d a.time a.pos a.vel t y w ∧
    (t = T ∨ SingularContact d y w)

theorem CollisionStep.prepend (h : CollisionStep d a b) (hb : StopsAt d T b) : StopsAt d T a := by
  obtain ⟨t,ht,y,w,hr,he⟩ := hb
  exact ⟨t,⟨h.1.trans ht.1,ht.2⟩,y,w,.trans h.path hr,he⟩

theorem collisionAlternative (hd : 0 < d) (ht : a.time < T)
    (h : Outgoing d a.pos a.vel) :
    StopsAt d T a ∨ ∃ z : ℕ → GasFrame N, z 0 = a ∧
      ∀ k, (z k).time < T ∧ CollisionStep d (z k) (z (k+1)) := by
  by_cases hs : StopsAt d T a
  · exact Or.inl hs
  let D := {b : GasFrame N // b.time < T ∧ Outgoing d b.pos b.vel ∧ ¬ StopsAt d T b}
  have step (b : D) : ∃ c : D, CollisionStep d b.val c.val := by
    have hn := b.property.2.2
    rcases b.property.2.1.advance hd b.property.1 with ⟨y,hy⟩ | ⟨t,ht,y,hx,hclear,hy,hh⟩
    · exact False.elim (hn ⟨T,⟨b.property.1,le_rfl⟩,y,_,hy,Or.inl rfl⟩)
    rcases hh with hb | ⟨w,i,j,n,hb,_,ho⟩
    · exact False.elim (hn ⟨t,⟨ht.1,ht.2.le⟩,y,_,hy,Or.inr hb⟩)
    let c : GasFrame N := ⟨t,y,w⟩
    have hc : CollisionStep d b.val c := by
      exact ⟨ht.1,hx,hclear,i,j,n,hb⟩
    exact ⟨⟨c,ht.2,ho,fun he => hn (hc.prepend he)⟩,hc⟩
  choose nextFrame hn using step
  let seq : ℕ → D := Nat.rec ⟨a,ht,h,hs⟩ (fun _ b => nextFrame b)
  exact Or.inr ⟨fun k => (seq k).val,rfl,fun k => ⟨(seq k).property.1,hn (seq k)⟩⟩
end P23081
