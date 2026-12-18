import ShellMoment
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : ℝ → V}
variable {n : ℕ} {r : Fin n → ℝ}

noncomputable def momentMap (ha : ContinuousOn A (Ioi 0)) (hr : ∀ i, 1 ≤ r i) :
    (Fin n → ℝ) →ₗ[ℝ] (Tests V →ₗ[ℝ] ℝ) where
  toFun a := ∑ i, a i • shellFunctional ha (hr i)
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum,mul_smul]

theorem momentEval (ha : ContinuousOn A (Ioi 0)) (hr : ∀ i, 1 ≤ r i)
    (a : Fin n → ℝ) (u : Tests V) :
    (∫ x, M x * mix r a x * obs A u x) = momentMap ha hr a u := by
  let f := fun (i : Fin n) (x : R3) => a i * (M x * shell plateau (r i) x * obs A u x)
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) := fun i _ => (obsInt ha (hr i) u).const_mul _
  calc
    _ = ∫ x, ∑ i, f i x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [mix,f,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [integral_finset_sum _ hi]
      simp [f,momentMap,LinearMap.sum_apply,shellFunctional,integral_const_mul]

theorem zeroMoments [FiniteDimensional ℝ V] (ha : ContinuousOn A (Ioi 0))
    (hr : ∀ i, 1 ≤ r i) (hn : Module.finrank ℝ (Tests V →ₗ[ℝ] ℝ) < n) :
    ∃ a : Fin n → ℝ, a ≠ 0 ∧ Homogeneous (range mode) (mix r a) ∧
      Homogeneous (profiles A) (mix r a) := by
  have hk : LinearMap.ker (momentMap ha hr) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi,Fintype.card_fin]
    exact hn
  obtain ⟨a,he,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hz (u : Tests V) : (∫ x, M x * mix r a x * obs A u x) = 0 := by
    rw [momentEval ha hr,LinearMap.mem_ker.mp he]; rfl
  refine ⟨a,hne,?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    simpa [obs] using hz (b,0)
  · rintro f ⟨m,hm⟩
    refine Eq.trans ?_ (hz (0,m))
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x = 0
    · have h : mix r a x = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [shellZero (hr i) (by simp [hx]),mul_zero]
      simp [h]
    simp [obs,mode,hm x hx]
end P23081
