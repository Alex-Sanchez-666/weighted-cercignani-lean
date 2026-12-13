import ReturnImpact
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ}

noncomputable def drift (x v : Fin N → R3) (u : ℝ) : Fin N → R3 :=
  fun i => x i + u • v i

theorem driftBack (x v : Fin N → R3) (a b : ℝ) :
    drift (drift x v a) (-v) b = drift x v (a-b) := by
  funext i
  simp only [drift,Pi.neg_apply]
  module

def ClosedGas (d : ℝ) (x : Fin N → R3) := ∀ i j, i ≠ j → d ≤ ‖x i-x j‖

inductive RegularPath (d : ℝ) : ℝ → (Fin N → R3) → (Fin N → R3) →
    ℝ → (Fin N → R3) → (Fin N → R3) → Prop
  | flight {s t : ℝ} (x v : Fin N → R3) (hst : s ≤ t)
      (safe : ∀ u ∈ Icc 0 (t-s), ClosedGas d (drift x v u))
      (clear : ∀ u ∈ Ioo 0 (t-s), drift x v u ∈ allowed d N) :
      RegularPath d s x v t (drift x v (t-s)) v
  | hit {t : ℝ} {x v w : Fin N → R3} {i j : Fin N} {n : R3}
      (h : BinaryHit d x v w i j n) : RegularPath d t x v t x w
  | trans {s t r : ℝ} {x y z v w u : Fin N → R3} :
      RegularPath d s x v t y w → RegularPath d t y w r z u → RegularPath d s x v r z u

variable {d s t : ℝ} {x y v w : Fin N → R3}

theorem RegularPath.monotone (h : RegularPath d s x v t y w) : s ≤ t := by
  induction h with
  | flight _ _ hs => exact hs
  | hit => exact le_rfl
  | trans _ _ a b => exact a.trans b

theorem RegularPath.forget (h : RegularPath d s x v t y w) (hs : 0 ≤ s) :
    ParticlePath d s ⟨N,x,v⟩ t ⟨N,y,w⟩ := by
  induction h with
  | flight x v hst => exact .flight hst x v
  | @hit t x v w i j n hb =>
    obtain ⟨hij,hn,hx,hi,ha,hb,hc,_⟩ := hb
    exact .hit hs x v w i j hij n hn hx hi ha hb hc
  | trans a b ha hb => exact .trans (ha hs) (hb (hs.trans a.monotone))

theorem RegularPath.reverse (h : RegularPath d s x v t y w) (T : ℝ) :
    RegularPath d (T-t) y (-w) (T-s) x (-v) := by
  induction h with
  | @flight s t x v hst safe clear =>
    have hr : (T-s)-(T-t) = t-s := by ring
    have he : drift (drift x v (t-s)) (-v) ((T-s)-(T-t)) = x := by
      rw [hr,driftBack,sub_self]; funext i; simp [drift]
    apply (congrArg (fun z => RegularPath d (T-t) (drift x v (t-s)) (-v) (T-s) z (-v)) he).mp
    refine RegularPath.flight _ _ (sub_le_sub_left hst T) ?_ ?_
    · intro u hu
      rw [driftBack]
      exact safe _ ⟨by linarith [hu.2],by linarith [hu.1]⟩
    intro u hu
    rw [driftBack]
    exact clear _ ⟨by linarith [hu.2],by linarith [hu.1]⟩
  | hit hb => exact .hit hb.reverse
  | trans _ _ ha hb => exact .trans hb ha
end P23081
