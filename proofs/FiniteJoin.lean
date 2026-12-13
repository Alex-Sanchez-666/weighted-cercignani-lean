import FiniteTrack
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d s t r T : ℝ} {x v y w z a b : Fin N → R3} {P : GasTuple N → Prop}
    {i j : Fin N} {n : R3} {u l : ℝ → GasTuple N}

theorem Route.regular (h : Route d s x v t y w) : RegularPath d s x v t y w := by
  induction h with
  | leg hh => exact hh.path
  | join _ hb _ ih ig => exact .trans (.trans ih (.hit hb)) ig

theorem FiniteTrack.join (hu : FiniteTrack P d s x v t y w u)
    (hb : BinaryHit d y w b i j n) (hl : FiniteTrack P d t y b r z a l)
    (h1 : Route d s x v t y w) (h2 : Route d t y b r z a) (hs : 0 ≤ s) :
    FiniteTrack P d s x v r z a (fun k => if k ≤ t then u k else l k) := by
  obtain ⟨hm,he,hp,ha⟩ := hu.selected
  obtain ⟨hn,_,hq,hc⟩ := hl.selected
  have ht := h1.strictTime.le
  have hr := h2.strictTime
  refine ⟨⟨Measurable.ite measurableSet_Iic hm hn,by simp [ht,he],?_,?_⟩,
    by simp [not_le.mpr hr,hl.finish],?_,?_⟩
  · intro k hk
    dsimp only
    split
    · rename_i hkt
      exact (hp k ⟨hk.1,hkt⟩).trans
        ((RegularPath.trans (.hit hb) h2.regular).forget (hs.trans ht))
    · rename_i hkt
      exact hq k ⟨(not_le.mp hkt).le,hk.2⟩
  · rw [ae_restrict_iff' measurableSet_Ioo] at ha hc ⊢
    filter_upwards [ha,hc,show ∀ᵐ k : ℝ, k ≠ t from by simp [ae_iff]] with k hk hl ht'
    intro hkr
    rcases lt_or_gt_of_ne ht' with hkt|hkt
    · rw [if_pos hkt.le]; exact hk ⟨hkr.1,hkt⟩
    rw [if_neg (not_le.mpr hkt)]
    exact hl ⟨hkt,hkr.2⟩
  · obtain ⟨A,hA,ha⟩ := hu.lines
    obtain ⟨B,hB,hb⟩ := hl.lines
    refine ⟨A ∪ B,hA.union hB,fun k hk => ?_⟩
    split
    · rename_i hkt; exact Or.inl (ha k ⟨hk.1,hkt⟩)
    · rename_i hkt; exact Or.inr (hb k ⟨(not_le.mp hkt).le,hk.2⟩)
  intro k hk
  split
  · rename_i hkt; exact hu.prefixPath k ⟨hk.1,hkt⟩
  · rename_i hkt; exact .join h1 hb (hl.prefixPath k ⟨not_le.mp hkt,hk.2⟩)

theorem Route.finiteTrack (h : Route d s x v t y w) (hs : 0 ≤ s) (hd : 0 < d)
    (ha : intercept (T-t) y (-w) ∉ lineBad d P) :
    ∃ u, FiniteTrack P d s x v t y w u := by
  induction h with
  | leg hh => exact hh.finiteTrack hs hd ha
  | join h1 hb h2 ih ig =>
    obtain ⟨u,hu⟩ := ih hs (lineBadTransfer (.trans (.hit hb) h2.regular) hd T ha)
    obtain ⟨l,hl⟩ := ig (hs.trans h1.strictTime.le) ha
    exact ⟨_,hu.join hb hl h1 h2 hs⟩
end P23081
