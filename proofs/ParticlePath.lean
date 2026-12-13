import ImpactEntropy
open MeasureTheory Real Set Filter
namespace P23081

inductive ParticlePath (d : ℝ) : ℝ → Cloud → ℝ → Cloud → Prop
  | flight {N : ℕ} {s t : ℝ} (hst : s ≤ t) (x v : Fin N → R3) :
      ParticlePath d s ⟨N,x,v⟩ t ⟨N,fun i => x i + (t-s) • v i,v⟩
  | hit {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (x v w : Fin N → R3) (i j : Fin N) (hij : i ≠ j)
      (n : R3) (hn : ‖n‖ = 1) (hx : x i-x j=d • n) (hi : inner ℝ (v i-v j) n < 0)
      (ha : w i = v i-kick (v i) (v j) n) (hb : w j = v j+kick (v i) (v j) n)
      (hc : ∀ k, k ≠ i → k ≠ j → w k = v k) :
      ParticlePath d t ⟨N,x,v⟩ t ⟨N,x,w⟩
  | trans {s t r : ℝ} {X Y Z : Cloud} :
      ParticlePath d s X t Y → ParticlePath d t Y r Z → ParticlePath d s X r Z

theorem twoChanges {N : ℕ} (f g : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j)
    (hc : ∀ k, k ≠ i → k ≠ j → g k = f k) (h : g i+g j ≤ f i+f j) :
    ∑ k, g k ≤ ∑ k, f k := by
  have he (k : Fin N) : g k - f k =
      (if i = k then g i - f i else 0) + (if j = k then g j - f j else 0) := by
    by_cases hi : k = i
    · subst k; simp [Ne.symm hij]
    by_cases hj : k = j
    · subst k; simp [hij]
    simp [hc k hi hj,Ne.symm hi,Ne.symm hj]
  rw [← sub_nonpos,← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun k _ => he k)]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  linarith

variable {d s t : ℝ} {X Y : Cloud}
theorem ParticlePath.countEq (h : ParticlePath d s X t Y) : Y.1 = X.1 := by
  induction h with
  | flight => rfl
  | hit => rfl
  | trans _ _ h₁ h₂ => exact h₂.trans h₁

theorem ParticlePath.virial (h : ParticlePath d s X t Y) (hd : 0 ≤ d) :
    particleSum (gasWeight t) Y ≤ particleSum (gasWeight s) X := by
  induction h with
  | @flight N s t hst x v =>
    apply Finset.sum_le_sum
    intro i _
    change gasWeight t (x i+(t-s) • v i,v i) ≤ gasWeight s (x i,v i)
    have he := weightTravel t s (x i+(t-s) • v i,v i)
    simp only [travel,back,add_sub_cancel_right] at he
    exact he.ge
  | @hit N t ht x v w i j hij n hn hx hi ha hb hc =>
    apply twoChanges (fun k => gasWeight t (x k,v k)) (fun k => gasWeight t (x k,w k)) i j hij
    · intro k h₁ h₂
      rw [hc k h₁ h₂]
    have he := virialImpact (v i) (v j) n hn hx hd ht hi
    simp only [gasWeight,ha,hb,kick]
    dsimp only at he
    linarith
  | trans _ _ h₁ h₂ => exact h₂.trans h₁
end P23081
