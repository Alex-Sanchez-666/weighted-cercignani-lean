import FlightCoverage
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {α : Type} [MeasurableSpace α] {s t : α → ℝ}
    {x v : α → Fin N → R3}

theorem driftSum (x v : Fin N → R3) (a b : ℝ) :
    drift (drift x v a) v b = drift x v (a+b) := by
  funext i; unfold drift; module

theorem legTest (d s t : ℝ) (x v : Fin N → R3) :
    ClearLeg d s t x v ↔ s < t ∧ ∀ p q : ℚ, 0 < (p:ℝ) → (q:ℝ) < t-s →
      ∀ u ∈ Icc 0 ((q:ℝ)-p), drift (drift x v p) v u ∈ allowed d N := by
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun p q hp hq u hu => ?_⟩
    rw [driftSum]
    exact h _ ⟨by linarith [hu.1],by linarith [hu.2]⟩
  rintro ⟨ht,h⟩
  refine ⟨ht,fun u hu => ?_⟩
  obtain ⟨p,hp,hpu⟩ := exists_rat_btwn hu.1
  obtain ⟨q,huq,hq⟩ := exists_rat_btwn hu.2
  have hh := h p q hp hq (u-p) ⟨by linarith,by linarith⟩
  rwa [driftSum,add_sub_cancel] at hh

theorem legMeas (d : ℝ) (hs : Measurable s) (ht : Measurable t)
    (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun a => ClearLeg d (s a) (t a) (x a) (v a)) := by
  simp_rw [legTest]
  apply Measurable.and (measurableSet_setOf.mp (measurableSet_lt hs ht))
  apply Measurable.forall; intro p
  apply Measurable.forall; intro q
  apply Measurable.imp measurable_const
  apply Measurable.imp (measurableSet_setOf.mp (measurableSet_lt measurable_const (ht.sub hs)))
  apply measurableSet_setOf.mp
  have hm : Measurable (fun a => (drift (x a) (v a) (p:ℝ),v a)) := by unfold drift; fun_prop
  exact hm (clearSectorOpen (N := N) d ((q:ℝ)-p)).measurableSet

theorem binaryHitMeas (d : ℝ) (i j : Fin N) {w : α → Fin N → R3} {n : α → R3}
    (hx : Measurable x) (hv : Measurable v) (hw : Measurable w) (hn : Measurable n) :
    Measurable (fun a => BinaryHit d (x a) (v a) (w a) i j (n a)) := by
  unfold BinaryHit kick
  refine Measurable.and measurable_const (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))))))
  · apply measurableSet_setOf.mp; apply measurableSet_eq_fun <;> fun_prop
  · apply measurableSet_setOf.mp; apply measurableSet_eq_fun <;> fun_prop
  · apply measurableSet_setOf.mp; apply measurableSet_lt <;> fun_prop
  · apply measurableSet_setOf.mp; apply measurableSet_eq_fun <;> fun_prop
  · apply measurableSet_setOf.mp; apply measurableSet_eq_fun <;> fun_prop
  · apply Measurable.forall; intro k
    apply Measurable.imp measurable_const; apply Measurable.imp measurable_const
    apply measurableSet_setOf.mp; apply measurableSet_eq_fun <;> fun_prop
  apply Measurable.forall; intro a
  apply Measurable.forall; intro b
  apply Measurable.imp measurable_const; apply Measurable.imp measurable_const
  apply Measurable.imp measurable_const
  apply measurableSet_setOf.mp; apply measurableSet_lt <;> fun_prop
end P23081
