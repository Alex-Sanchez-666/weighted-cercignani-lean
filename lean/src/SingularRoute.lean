import AttachmentFlight
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d T : ℝ} {a b : GasFrame N}

def clearsHorizon (d T : ℝ) (a : GasFrame N) :=
  ∀ t < T, ∀ y w, Route d a.time a.pos a.vel t y w → ¬ SingularContact d y w

theorem clearsHorizon.next (ha : clearsHorizon d T a) (h : CollisionStep d a b) :
    clearsHorizon d T b := by
  obtain ⟨ht,hx,hc,i,j,n,hh⟩ := h
  have hr : Route d a.time a.pos a.vel b.time b.pos a.vel := by
    rw [hx]
    exact .leg ⟨ht,hc⟩
  exact fun t ht y w hg => ha t ht y w (.join hr hh hg)
theorem codeWithoutSingular (hd : 0 < d) (ht : a.time < T) (ho : Outgoing d a.pos a.vel)
    (hr : clearsHorizon d T a) :
    ∃ l, ValidCode d T a.time a.pos a.vel l := by
  by_contra hn
  let D := {b : GasFrame N // b.time < T ∧ Outgoing d b.pos b.vel ∧
    clearsHorizon d T b ∧ ¬ ∃ l, ValidCode d T b.time b.pos b.vel l}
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
    have hy : Route d b.val.time b.val.pos b.val.vel t y b.val.vel := by
      unfold y
      rw [← heq]
      exact .leg ⟨lt_add_of_pos_right _ hu.1,by rwa [heq]⟩
    have hlt : t < T := by unfold t; linarith [lt_of_le_of_ne hu.2 hl]
    obtain ⟨w,i,j,n,hb⟩ := (resolveContact hd (flightClosure hu.1 hc u ⟨hu.1.le,le_rfl⟩)
      (he.resolve_left hl) (fun _ _ hij eq => contactSign hu.1 hc hij eq)).resolve_left (hr t hlt _ _ hy)
    let c : GasFrame N := ⟨t,y,w⟩
    have hs : CollisionStep d b.val c := by
      change CollisionStep d b.val ⟨t,y,w⟩
      simp only [CollisionStep,heq]
      exact ⟨lt_add_of_pos_right _ hu.1,rfl,hc,i,j,n,hb⟩
    exact ⟨⟨c,hlt,hb.outgoing hd,hr.next hs,fun h => hf (hs.code hd h)⟩,hs⟩
  choose nextFrame hs using step
  let seq : ℕ → D := Nat.rec ⟨a,ht,ho,hr,hn⟩ (fun _ b => nextFrame b)
  exact (show CollisionChain d T (fun k => (seq k).val) from
    ⟨fun k => (seq k).property.1,fun k => hs (seq k)⟩).impossible hd

theorem singularBefore (hd : 0 < d) (ht : a.time < T) (ho : Outgoing d a.pos a.vel)
    (hn : ¬ ∃ l, ValidCode d T a.time a.pos a.vel l) :
    ∃ t ∈ Ioo a.time T, ∃ y w, Route d a.time a.pos a.vel t y w ∧ SingularContact d y w := by
  have hh := mt (codeWithoutSingular hd ht ho) hn
  unfold clearsHorizon at hh
  push_neg at hh
  obtain ⟨t,ht',y,w,hy,hs⟩ := hh
  obtain ⟨l,hl,_⟩ := hy.encode hd
  exact ⟨t,⟨hl.duration,ht'⟩,y,w,hy,hs⟩
end P23081
