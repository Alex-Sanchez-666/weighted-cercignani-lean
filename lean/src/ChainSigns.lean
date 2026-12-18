import ChainLimit
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem risingLimit {f : ℕ → ℝ} {a : ℝ} (ht : Tendsto f atTop (𝓝 a))
    (hm : ∀ᶠ k in atTop, f k ≤ f (k+1)) : ∀ᶠ k in atTop, f k ≤ a := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 hm
  filter_upwards [eventually_ge_atTop K] with k hk
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop k] with m hm
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (hK m (hk.trans hm))

variable {N : ℕ} {d T : ℝ} {z : ℕ → GasFrame N} {X V : Fin N → R3}

theorem CollisionChain.projected (h : CollisionChain d T z)
    (hx : ∀ i, Tendsto (fun k => (z k).pos i) atTop (𝓝 (X i)))
    (hv : ∀ i, Tendsto (fun k => (z k).vel i) atTop (𝓝 (V i))) (i j : Fin N) :
    ∀ᶠ k in atTop, inner ℝ ((z k).pos i-(z k).pos j) (V i-V j) ≤
      inner ℝ (X i-X j) (V i-V j) := by
  apply risingLimit (((hx i).sub (hx j)).inner tendsto_const_nhds)
  have hh : ∀ᶠ k in atTop, 0 ≤ inner ℝ ((z k).vel i-(z k).vel j) (V i-V j) := by
    by_cases he : V i-V j = 0
    · simp [he]
    have hl := ((hv i).sub (hv j)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := V i-V j))
    exact (hl.eventually (lt_mem_nhds (by rw [real_inner_self_eq_norm_sq]; positivity :
      0 < inner ℝ (V i-V j) (V i-V j)))).mono fun _ hk => le_of_lt hk
  filter_upwards [hh] with k hk
  have he : (z (k+1)).pos i-(z (k+1)).pos j =
      ((z k).pos i-(z k).pos j) + ((z (k+1)).time-(z k).time) • ((z k).vel i-(z k).vel j) := by
    rw [(h.step k).2.1]; unfold drift; module
  rw [he,inner_add_left,real_inner_smul_left]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (h.step k).1.le) hk)

theorem CollisionChain.lateSign (h : CollisionChain d T z) (hd : 0 < d)
    (hx : ∀ i, Tendsto (fun k => (z k).pos i) atTop (𝓝 (X i)))
    (hv : ∀ i, Tendsto (fun k => (z k).vel i) atTop (𝓝 (V i))) (i j : Fin N) :
    ∀ᶠ k in atTop, ∀ n, BinaryHit d (z (k+1)).pos (z k).vel (z (k+1)).vel i j n →
      inner ℝ (V i-V j) n ≤ 0 := by
  have hl := ((hx i).sub (hx j)).comp (tendsto_add_atTop_nat 1)
  have hm := (hv i).sub (hv j)
  have hu := hl.inner (𝕜 := ℝ) (hm.add (hm.comp (tendsto_add_atTop_nat 1)))
  by_cases he : inner ℝ (X i-X j) (V i-V j) = 0
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually (h.projected hx hv i j)] with k hk
    intro n hb
    change inner ℝ ((z (k+1)).pos i-(z (k+1)).pos j) (V i-V j) ≤ _ at hk
    rw [he,hb.2.2.1,real_inner_smul_left,real_inner_comm] at hk
    exact nonpos_of_mul_nonpos_right hk hd
  have hne : inner ℝ (X i-X j) (V i-V j + (V i-V j)) ≠ 0 := by rw [inner_add_right]; exact by intro h; apply he; linarith
  filter_upwards [hu.eventually (eventually_ne_nhds hne)] with k hk
  intro n hb
  exfalso
  apply hk
  simp only [Function.comp_apply,hb.2.2.1,real_inner_smul_left]
  rw [real_inner_comm,inner_add_left,hb.reflection,add_neg_cancel,mul_zero]
end P23081
