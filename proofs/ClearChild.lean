import ClearPast
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}

noncomputable def recoil (x : GasTuple s) (i : Fin s) (w n : R3) : GasState :=
  ((x i).1,(x i).2-backwardKick (x i).2 w n)

noncomputable def addedState (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) : GasState :=
  ((x i).1-d • n,w+backwardKick (x i).2 w n)

theorem ClearPast.child (hx : ClearPast d η t x) (hη : 0 < η) (hn : ‖n‖ = 1)
    (hg : η ≤ |inner ℝ ((x i).2-w) n|)
    (ha : ∀ j, j ≠ i → ClearPair d η t (addedState d x i w n) (x j))
    (hr : ∀ j, j ≠ i → ClearPair d η t (recoil x i w n) (x j)) :
    ClearPast d η t (attachParticle d x i w n) := by
  let y := attachParticle d x i w n
  have he : y i.succ = recoil x i w n := by simp [y,attachParticle,recoil]
  have hf (j : Fin s) (hj : j ≠ i) : y j.succ = x j := by simp [y,attachParticle,hj]
  have hb (j : Fin s) : ClearPair d η t (y 0) (y j.succ) := by
    by_cases hj : j = i
    · subst j
      rw [he]
      exact (pairAtBirth hη hn hg (x i).1 d t).symm
    rw [hf _ hj]
    exact ha j hj
  intro a b hab
  change ClearPair d η t (y a) (y b)
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact False.elim (hab rfl)
  · exact hb _
  · exact (hb _).symm
  next a b =>
    have h : a ≠ b := fun h => hab (congrArg Fin.succ h)
    by_cases h₁ : a = i
    · subst a
      rw [he,hf _ h.symm]
      exact hr _ h.symm
    rw [hf _ h₁]
    by_cases h₂ : b = i
    · subst b
      rw [he]
      exact (hr _ h₁).symm
    rw [hf _ h₂]
    exact hx _ _ h

def VelocityCut (η V : ℝ) (z u : GasState) :=
  OffLine η (z.1-u.1) (z.2-u.2) ∧ ‖z.2-u.2‖ ≤ V

theorem ClearPast.offLineChild (hx : ClearPast d η t x) (hd : 0 < d) (hη : 0 < η)
    (hn : ‖n‖ = 1) (hg : η ≤ |inner ℝ ((x i).2-w) n|)
    (hp : x ∈ permitted ρ s) {V : ℝ} (hs : d*V < (ρ-2*d)*η)
    (ha : ∀ j, j ≠ i → VelocityCut η V (addedState d x i w n) (x j))
    (hr : ∀ j, j ≠ i → VelocityCut η V (recoil x i w n) (x j)) :
    ClearPast d η t (attachParticle d x i w n) := by
  have hh : d*V < (ρ-d-d)*η := by linarith
  apply hx.child hη hn hg
  · intro j hj
    refine pairFromLine hη ?_ (ha j hj).2 hh (ha j hj).1
    change ρ-d ≤ ‖(x i).1-d • n-(x j).1‖
    rw [sub_right_comm]
    have he := norm_sub_norm_le ((x i).1-(x j).1) (d • n)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd,hn,mul_one] at he
    exact (sub_le_sub (hp i j hj.symm).le le_rfl).trans he
  intro j hj
  refine pairFromLine hη ?_ (hr j hj).2 hh (hr j hj).1
  exact (sub_le_self ρ hd.le).trans (hp i j hj.symm).le
end P23081
