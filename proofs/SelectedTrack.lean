import LineAvoid
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {s t d : ℝ} {x v y w : Fin N → R3}

def SelectedTrack (P : GasTuple N → Prop) (d s : ℝ) (x v : Fin N → R3) (t : ℝ) (y w : Fin N → R3)
    (u : ℝ → GasTuple N) : Prop :=
  Measurable u ∧ u s = zipPhase N (x,v) ∧
  (∀ r ∈ Icc s t, ParticlePath d r (packSector N (u r)) t ⟨N,y,w⟩) ∧
  ∀ᵐ r ∂volume.restrict (Ioo s t), u r ∈ permitted d N ∧ P (u r)

theorem RegularPath.selected {P : GasTuple N → Prop} {T : ℝ} (h : RegularPath d s x v t y w) (hs : 0 ≤ s)
    (hd : 0 < d) (ha : intercept (T-t) y (-w) ∉ lineBad d P) :
    ∃ u, SelectedTrack P d s x v t y w u := by
  induction h with
  | @flight s t x v hst safe clear =>
    let u := fun r : ℝ => zipPhase N (drift x v (r-s),v)
    refine ⟨u,(zipMeas N).comp (show Measurable (fun r : ℝ => (drift x v (r-s),v)) by
      unfold drift; fun_prop),?_,?_,?_⟩
    · have he : drift x v (s-s) = x := by funext i; simp [drift]
      simp only [u,he]
    · intro r hr
      have he : drift (drift x v (r-s)) v (t-r) = drift x v (t-s) := by
        funext i
        simp only [drift]; module
      rw [← he]
      exact ParticlePath.flight hr.2 _ _
    have hh := lineBadTransfer (RegularPath.flight x v hst safe clear) hd T ha
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (lineGoodFlight hh)] with r hr hu
    exact ⟨clear (r-s) ⟨by linarith [hr.1],by linarith [hr.2]⟩,hu⟩
  | @hit t x v w i j n hb =>
    refine ⟨fun _ => zipPhase N (x,v),measurable_const,rfl,?_,?_⟩
    · intro r hr
      rw [le_antisymm hr.2 hr.1]
      exact (RegularPath.hit hb).forget hs
    simp
  | @trans s t r x y z v w a h₁ h₂ ih₁ ih₂ =>
    have hb₀ := ha
    obtain ⟨u,hu,he,hp,ha⟩ := ih₁ hs (lineBadTransfer h₂ hd T ha)
    obtain ⟨b,hb,_,hq,hc⟩ := ih₂ (hs.trans h₁.monotone) hb₀
    refine ⟨fun k => if k ≤ t then u k else b k,
      Measurable.ite measurableSet_Iic hu hb,by simp only [if_pos h₁.monotone,he],?_,?_⟩
    · intro k hk
      dsimp only
      split
      · rename_i hkt
        exact (hp k ⟨hk.1,hkt⟩).trans (h₂.forget (hs.trans h₁.monotone))
      · rename_i hkt
        exact hq k ⟨(not_le.mp hkt).le,hk.2⟩
    rw [ae_restrict_iff' measurableSet_Ioo] at ha hc ⊢
    filter_upwards [ha,hc,show ∀ᵐ k : ℝ, k ≠ t from by simp [ae_iff]] with k hk hl ht
    intro hkr
    rcases lt_or_gt_of_ne ht with hkt|hkt
    · rw [if_pos hkt.le]; exact hk ⟨hkr.1,hkt⟩
    rw [if_neg (not_le.mpr hkt)]
    exact hl ⟨hkt,hkr.2⟩
end P23081
