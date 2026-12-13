import TwoSidedFlow
open MeasureTheory Set Filter
namespace P23081
variable {N : ℕ} {d s t : ℝ} {x v y w : Fin N → R3}

theorem permuteAllowed (hx : x ∈ allowed d N) (p : Equiv.Perm (Fin N)) :
    x ∘ p ∈ allowed d N := fun _ _ hij => hx _ _ (p.injective.ne hij)

theorem BinaryHit.permute {i j : Fin N} {n : R3} (h : BinaryHit d x v w i j n)
    (p : Equiv.Perm (Fin N)) :
    BinaryHit d (x ∘ p) (v ∘ p) (w ∘ p) (p.symm i) (p.symm j) n := by
  obtain ⟨hij,hn,hx,hi,ha,hb,hc,hs⟩ := h
  simp only [BinaryHit,Function.comp_apply,Equiv.apply_symm_apply,Equiv.eq_symm_apply]
  refine ⟨p.symm.injective.ne hij,hn,hx,hi,ha,hb,?_,?_⟩
  · exact fun k hk hl => hc (p k) (fun he => hk (p.eq_symm_apply.mpr he)) (fun he => hl (p.eq_symm_apply.mpr he))
  exact fun a b hab h₁ h₂ => hs (p a) (p b) (p.injective.ne hab) h₁ h₂

theorem Route.permute (h : Route d s x v t y w) (p : Equiv.Perm (Fin N)) :
    Route d s (x ∘ p) (v ∘ p) t (y ∘ p) (w ∘ p) := by
  induction h with
  | leg h => exact .leg ⟨h.1,fun u hu => permuteAllowed (h.2 u hu) p⟩
  | join _ h _ a b => exact .join a (h.permute p) b

def permuteSector (p : Equiv.Perm (Fin N)) (z : Sector N) : Sector N :=
  (z.1 ∘ p,z.2 ∘ p)

theorem permuteChosen (hd : 0 < d) (hx : x ∈ allowed d N) (p : Equiv.Perm (Fin N))
    (h : ∃ l, ValidCode d t 0 x v l) :
    sectorEvolve d N ((x ∘ p,v ∘ p),t) =
      permuteSector p (sectorEvolve d N ((x,v),t)) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm,he⟩ := (hl.route.permute p).encode hd
  rw [sectorChosen hd hx hl,sectorChosen hd (permuteAllowed hx p) hm,he]
  rfl

theorem permuteEvolve (hd : 0 < d) (hx : x ∈ allowed d N) (p : Equiv.Perm (Fin N)) :
    sectorEvolve d N ((x ∘ p,v ∘ p),t) =
      permuteSector p (sectorEvolve d N ((x,v),t)) := by
  by_cases h : ∃ l, ValidCode d t 0 x v l
  · exact permuteChosen hd hx p h
  have hh : ¬ ∃ l, ValidCode d t 0 (x ∘ p) (v ∘ p) l := by
    rintro ⟨l,hl⟩
    have hr := hl.route.permute p.symm
    have he (u : Fin N → R3) : (u ∘ p) ∘ p.symm = u := by funext k; simp
    rw [he x,he v] at hr
    obtain ⟨m,hm,_⟩ := hr.encode hd
    exact h ⟨m,hm⟩
  rw [(sectorSpec d N).2.2 _ (by rintro ⟨l,_,hl⟩; exact hh ⟨l,hl⟩),
    (sectorSpec d N).2.2 _ (by rintro ⟨l,_,hl⟩; exact h ⟨l,hl⟩)]
  rfl
end P23081
