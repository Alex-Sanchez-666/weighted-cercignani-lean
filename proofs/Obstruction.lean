import MomentKernel
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081
variable {K : Kernel} {ν q : ℝ}

theorem distantShells (ha : AngularGrowth K ν) (hn : 0 ≤ ν) (hq : K.γ + ν < q)
    (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : Fin n → ℝ, (∀ i, 1 ≤ r i) ∧ Separated r ∧
      ∀ i, quadraticForm K (shell plateau (r i)) < δ * energy q (shell plateau (r i)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and (shellDecay ha hn hq hd))
  have hr := (hR R le_rfl).1
  refine ⟨fun i => R + i.val,fun i => (hR _ (le_add_of_nonneg_right (by positivity))).1,
    ?_,fun i => (hR _ (le_add_of_nonneg_right (by positivity))).2⟩
  intro i j h
  have ht : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  dsimp only
  nlinarith [show (0:ℝ) ≤ i.val by positivity]

theorem mixSmall {n : ℕ} (hn : 0 < (n:ℝ)) {r a : Fin n → ℝ} (hs : Separated r)
    (hne : a ≠ 0) {c : ℝ}
    (hb : ∀ i, quadraticForm K (shell plateau (r i)) < c / n * energy q (shell plateau (r i))) :
    quadraticForm K (mix r a) < c * energy q (mix r a) := by
  refine lt_of_le_of_lt (mixForm r a K) ?_
  rw [mixEnergy a hs]
  have he : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := he
  calc
    _ < (n:ℝ) * ∑ j, a j ^ 2 * (c / n * energy q (shell plateau (r j))) := by
      apply mul_lt_mul_of_pos_left _ hn
      exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j).le (sq_nonneg _))
        ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hb i) (sq_pos_of_ne_zero hi)⟩
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ℝ → V}

theorem obstruction (ha : AngularGrowth K ν) (hn : 0 ≤ ν) (hq : K.γ + ν < q)
    (hA : ContinuousOn A (Ioi 0)) {c : ℝ} (hc : 0 < c) :
    ∃ h, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ Homogeneous (range mode) h ∧
      Homogeneous (profiles A) h ∧ quadraticForm K h < c * energy q h := by
  let n := Module.finrank ℝ (Tests V →ₗ[ℝ] ℝ) + 1
  have hp : 0 < (n:ℝ) := by unfold n; positivity
  obtain ⟨r,hr,hs,hb⟩ := distantShells ha hn hq n (div_pos hc hp)
  obtain ⟨a,hne,hm,hf⟩ := zeroMoments hA hr (Nat.lt_succ_self _)
  exact ⟨mix r a,mixSmooth r a,mixCompact r a,hm,hf,mixSmall hp hs hne hb⟩
end P23081
