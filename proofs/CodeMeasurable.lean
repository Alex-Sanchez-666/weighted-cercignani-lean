import LegMeasurable
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {α : Type} [MeasurableSpace α] {s T : α → ℝ}
    {x v : α → Fin N → R3}

theorem codeMeas (d : ℝ) (hT : Measurable T) (hs : Measurable s)
    (hx : Measurable x) (hv : Measurable v) (l : FlightCode N) :
    Measurable (fun a => ValidCode d (T a) (s a) (x a) (v a) l) ∧
    Measurable (fun a => runCode d (T a) (s a) (x a) (v a) l) := by
  induction l generalizing s x v with
  | nil =>
    simp only [ValidCode,runCode]
    exact ⟨legMeas d hs hT hx hv,by unfold drift; fun_prop⟩
  | cons p l ih =>
    have ht : Measurable (fun a => nextTime d (s a) (x a) (v a) p) := by
      unfold nextTime exitRoot grazingEq qa qb qc sepX sepV intercept; fun_prop
    have hy : Measurable (fun a => nextPos d (s a) (x a) (v a) p) := by
      unfold nextPos drift; fun_prop
    have hn : Measurable (fun a => nextNormal d (s a) (x a) (v a) p) := by
      unfold nextNormal; fun_prop
    have hw : Measurable (fun a => nextVel d (s a) (x a) (v a) p) := by
      apply measurable_pi_lambda
      intro k
      unfold nextVel bounce kick
      split_ifs <;> fun_prop
    have hh := ih ht hy hw
    simp only [ValidCode,runCode]
    exact ⟨(legMeas d hs ht hx hv).and ((binaryHitMeas d p.1 p.2 hy hv hw hn).and hh.1),hh.2⟩

open Classical in
theorem selectMeas {β : Type} [MeasurableSpace β] {ι : Type} [Countable ι] [Nonempty ι]
    (P : α → ι → Prop) (F : α → ι → β) (G : α → β)
    (hp : ∀ i, Measurable (fun x => P x i)) (hf : ∀ i, Measurable (fun x => F x i))
    (hg : Measurable G) :
    ∃ H : α → β, Measurable H ∧ (∀ x, (∃ i, P x i) → ∃ i, P x i ∧ H x = F x i) ∧
      ∀ x, (¬ ∃ i, P x i) → H x = G x := by
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let Q := fun x n => P x (e n) ∨ ¬ ∃ i, P x i
  have hq : ∀ x, ∃ n, Q x n := by
    intro x
    by_cases h : ∃ i, P x i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨n,rfl⟩ := he i
      exact ⟨n,Or.inl hi⟩
    exact ⟨0,Or.inr h⟩
  have hm : Measurable (fun x => ∃ i, P x i) := Measurable.exists hp
  let k := fun x => Nat.find (hq x)
  have hk : Measurable k := measurable_find hq (fun n =>
    measurableSet_setOf.mpr ((hp (e n)).or hm.not))
  have hu : Measurable (fun p : α × ℕ => F p.1 (e p.2)) :=
    measurable_from_prod_countable_left (fun n => hf (e n))
  refine ⟨fun x => if ∃ i, P x i then F x (e (k x)) else G x,
    Measurable.ite (measurableSet_setOf.mpr hm) (hu.comp (measurable_id.prodMk hk)) hg,?_,?_⟩
  · intro x h
    exact ⟨e (k x),(Nat.find_spec (hq x)).resolve_right (not_not.mpr h),if_pos h⟩
  exact fun x h => if_neg h
end P23081
