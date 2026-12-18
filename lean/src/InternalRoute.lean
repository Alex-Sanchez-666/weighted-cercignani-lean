import PartialCancel
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {d s t T : ℝ} {x v y w z u : Fin N → R3}

inductive InternalRoute (c : Fin N → Bool) (d : ℝ) : ℝ → (Fin N → R3) → (Fin N → R3) →
    ℝ → (Fin N → R3) → (Fin N → R3) → Prop
  | leg {s t x v} (h : ClearLeg d s t x v) : InternalRoute c d s x v t (drift x v (t-s)) v
  | join {s t r x y z v w u a i j n} :
      InternalRoute c d s x v t y w → BinaryHit d y w u i j n → c i = c j →
      InternalRoute c d t y u r z a → InternalRoute c d s x v r z a

variable {c : Fin N → Bool}

theorem InternalRoute.route (h : InternalRoute c d s x v t y w) : Route d s x v t y w := by
  induction h with
  | leg ha => exact .leg ha
  | join _ hb _ _ ih ig => exact .join ih hb ig

theorem InternalRoute.reverse (h : InternalRoute c d s x v t y w) (T : ℝ) :
    InternalRoute c d (T-t) y (-w) (T-s) x (-v) := by
  induction h with
  | @leg s t x v hc =>
    have hr : T-s-(T-t) = t-s := by ring
    have hb : ClearLeg d (T-t) (T-s) (drift x v (t-s)) (-v) := by
      refine ⟨by linarith [hc.1],fun b hb => ?_⟩
      rw [driftBack]
      exact hc.2 _ ⟨by linarith [hb.2],by linarith [hb.1]⟩
    have he := InternalRoute.leg (c := c) hb
    rw [hr,driftBack,sub_self,show drift x v 0 = x by funext k; simp [drift]] at he
    exact he
  | join _ hb hc _ ha hg => exact .join hg hb.reverse hc ha

def crossClear (c : Fin N → Bool) (d : ℝ) (x : Fin N → R3) :=
  ∀ i j, c i ≠ c j → d < ‖x i-x j‖

theorem InternalRoute.prefix (h : InternalRoute c d s x v T z u) (hs : s < t) (ht : t < T) :
    ∃ y w, Route d s x v t y w ∧ crossClear c d y := by
  induction h with
  | @leg s T x v hh =>
    have ha : ClearLeg d s t x v :=
      ⟨hs,fun r hr => hh.2 r ⟨hr.1,hr.2.trans (sub_lt_sub_right ht s)⟩⟩
    exact ⟨_,_,.leg ha,fun i j hij => hh.2 _ ⟨sub_pos.mpr hs,sub_lt_sub_right ht s⟩ i j
      (fun he => hij (congrArg c he))⟩
  | @join s r T x y z v w u a i j n h1 hb hc h2 ih ig =>
    rcases lt_trichotomy t r with hl|he|hg
    · exact ih hs hl
    · subst t
      refine ⟨_,_,h1.route,fun p q hp => hb.2.2.2.2.2.2.2 p q (fun e => hp (congrArg c e)) ?_ ?_⟩
      · rintro ⟨rfl,rfl⟩; exact hp hc
      rintro ⟨rfl,rfl⟩; exact hp hc.symm
    obtain ⟨b,l,ha,he⟩ := ig hg ht
    exact ⟨_,_,.join h1.route hb ha,he⟩
end P23081
