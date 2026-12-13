import PathReadout
open MeasureTheory Real Set Filter
namespace P23081
variable {N s : ℕ}

theorem positionMultiplicity (k : Fin s) (i j : Fin N) :
    (∑ e : Fin s ↪ Fin N, if e k = i then (1:ℝ) else 0) =
     ∑ e : Fin s ↪ Fin N, if e k = j then (1:ℝ) else 0 := by
  apply Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin s)) (Equiv.swap i j))
  intro e
  change (if e k = i then _ else _) = if Equiv.swap i j (e k) = j then _ else _
  simp only [show Equiv.swap i j (e k) = j ↔ e k = i by
    rw [← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_right]]

theorem positionSum (k : Fin s) (i : Fin N) (f : Fin N → ℝ) :
    (∑ e : Fin s ↪ Fin N, f (e k)) =
    (∑ e : Fin s ↪ Fin N, if e k = i then (1:ℝ) else 0)*(∑ j, f j) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ e : Fin s ↪ Fin N, ∑ j, (if e k = j then (1:ℝ) else 0)*f j := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul,positionMultiplicity k j i]

theorem tupleSumMono (s : ℕ) {f g : Fin N → ℝ} (hh : ∑ i, g i ≤ ∑ i, f i) :
    (∑ e : Fin s ↪ Fin N, ∑ k, g (e k)) ≤ ∑ e : Fin s ↪ Fin N, ∑ k, f (e k) := by
  rw [Finset.sum_comm,Finset.sum_comm (f := fun e : Fin s ↪ Fin N => fun k => f (e k))]
  apply Finset.sum_le_sum
  intro k _
  by_cases hn : 0 < N
  · rw [positionSum k ⟨0,hn⟩ g,positionSum k ⟨0,hn⟩ f]
    exact mul_le_mul_of_nonneg_left hh (Finset.sum_nonneg fun _ _ => by split <;> simp)
  haveI : IsEmpty (Fin s ↪ Fin N) := ⟨fun e => hn (Nat.zero_lt_of_lt (e k).isLt)⟩
  simp

noncomputable def cloudTupleWeight (s : ℕ) (t : ℝ) (z : Cloud) :=
  ∑ i : Fin s ↪ Fin z.1, tupleWeight t (picked i z.2)

theorem ParticlePath.tupleVirial {d t r : ℝ} {X Y : Cloud} (h : ParticlePath d r X t Y)
    (hd : 0 ≤ d) (s : ℕ) : cloudTupleWeight s t Y ≤ cloudTupleWeight s r X := by
  have he := h.countEq
  have hh := h.virial hd
  obtain ⟨n,x⟩ := X
  obtain ⟨m,y⟩ := Y
  change m = n at he
  subst m
  exact tupleSumMono s (g := fun i => gasWeight t (y.1 i,y.2 i))
    (f := fun i => gasWeight r (x.1 i,x.2 i)) hh
end P23081
