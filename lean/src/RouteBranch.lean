import RouteGlue
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {x v y w z u : Fin N → R3} {d s t T : ℝ} {i j : Fin N} {n : R3}

theorem Route.endSign (h : Route d s x v t y w) (hij : i ≠ j) (he : d = ‖y i-y j‖) :
    inner ℝ (w i-w j) (y i-y j) ≤ 0 := by
  induction h with
  | leg hh => exact contactSign (sub_pos.mpr hh.1) hh.2 hij he
  | join _ _ _ _ ih => exact ih he

theorem Route.noHitStart (h : Route d s x v t y w) (hd : 0 < d)
    (hb : BinaryHit d x v u i j n) : False := by
  have hh := (h.reverse t).endSign hb.1 (hb.distance hd).symm
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,← neg_sub,inner_neg_left,hb.2.2.1,
    real_inner_smul_right] at hh
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg hd hb.2.2.2.1)).not_ge hh

theorem AfterCut.interior (h : AfterCut d t y w T z u) (hd : 0 < d)
    (hy : y ∈ allowed d N) : Route d t y w T z u := by
  rcases h with h|⟨_,_,_,_,hb,_⟩
  · exact h
  exact False.elim (hb.boundary hd hy)

theorem AfterCut.collision (h : AfterCut d t y w T z u) (hd : 0 < d)
    (hb : BinaryHit d y w v i j n) : Route d t y v T z u := by
  rcases h with h|⟨a,_,_,_,ha,hr⟩
  · exact False.elim (h.noHitStart hd hb)
  rwa [hb.uniqueVelocity ha hd]
end P23081
