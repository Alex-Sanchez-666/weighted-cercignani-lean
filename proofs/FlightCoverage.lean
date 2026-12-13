import FlightCode
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d T : ℝ} {a b : GasFrame N}

theorem CollisionStep.code (h : CollisionStep d a b) (hd : 0 < d)
    (hb : ∃ l, ValidCode d T b.time b.pos b.vel l) :
    ∃ l, ValidCode d T a.time a.pos a.vel l := by
  obtain ⟨l,hl⟩ := hb
  obtain ⟨ht,hx,hc,i,j,n,hh⟩ := h
  rw [hx] at hh hl
  obtain ⟨he,hy,hn,hw⟩ := hh.predict hd
  exact ⟨(i,j)::l,by rw [ValidCode,he,hy,hw,hn]; exact ⟨⟨ht,hc⟩,hh,hl⟩⟩

theorem codeExists (hd : 0 < d) (ht : a.time < T) (ho : Outgoing d a.pos a.vel)
    (hr : RegularRay d (intercept a.time a.pos a.vel)) :
    ∃ l, ValidCode d T a.time a.pos a.vel l := by
  by_contra hn
  let D := {b : GasFrame N // b.time < T ∧ Outgoing d b.pos b.vel ∧
    RegularRay d (intercept b.time b.pos b.vel) ∧ ¬ ∃ l, ValidCode d T b.time b.pos b.vel l}
  have step (b : D) : ∃ c : D, CollisionStep d b.val c.val := by
    obtain ⟨ht,ho,hr,hf⟩ := b.property
    obtain ⟨u,hu,hc,he⟩ := ho.firstFlight (sub_pos.mpr ht)
    have hl : u ≠ T-b.val.time := by
      intro h
      apply hf
      exact ⟨[],by rw [ValidCode,ClearLeg,← h]; exact ⟨ht,hc⟩⟩
    let t := b.val.time+u
    let y := drift b.val.pos b.val.vel u
    have heq : t-b.val.time = u := add_sub_cancel_left _ _
    have hy : RegularRay d (intercept t y b.val.vel) := by
      have h := interceptDrift b.val.pos b.val.vel b.val.time t
      rw [heq] at h
      exact h.symm ▸ hr
    obtain ⟨w,i,j,n,hb⟩ := (resolveContact hd (flightClosure hu.1 hc u ⟨hu.1.le,le_rfl⟩)
      (he.resolve_left hl) (fun _ _ hij eq => contactSign hu.1 hc hij eq)).resolve_left hy.nonsingular
    let c : GasFrame N := ⟨t,y,w⟩
    have hs : CollisionStep d b.val c := by
      change CollisionStep d b.val ⟨t,y,w⟩
      simp only [CollisionStep,heq]
      exact ⟨lt_add_of_pos_right _ hu.1,rfl,hc,i,j,n,hb⟩
    have hlt : t < T := by unfold t; linarith [lt_of_le_of_ne hu.2 hl]
    exact ⟨⟨c,hlt,hb.outgoing hd,hb.transfer hd hy,fun h => hf (hs.code hd h)⟩,hs⟩
  choose nextFrame hs using step
  let seq : ℕ → D := Nat.rec ⟨a,ht,ho,hr,hn⟩ (fun _ b => nextFrame b)
  exact (show CollisionChain d T (fun k => (seq k).val) from
    ⟨fun k => (seq k).property.1,fun k => hs (seq k)⟩).impossible hd

theorem regularCode {z : Cloud} (hd : 0 < d) (hz : z ∈ noOverlap d)
    (hr : RegularRay d (intercept 0 z.2.1 z.2.2)) (ht : 0 < T) :
    ∃ l, ValidCode d T 0 z.2.1 z.2.2 l :=
  codeExists (a := ⟨0,z.2.1,z.2.2⟩) hd ht (fun i j hij => Or.inl (hz i j hij)) hr
end P23081
