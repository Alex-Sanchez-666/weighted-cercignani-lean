import MixedRadial
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {u : ℕ → Vel d → ℝ} {v : Vel d → ℝ} {M : ℝ}

lemma mixed_grow (hd : 2 ≤ d) (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (hv : SqInt v) (hc : Continuous v) (hp : 0 < mass2 v)
    (hs : SpinClose (fun n => variation (u n) v)) {x : ℕ → Vel d}
    (hx : Tendsto x atTop (𝓝 0)) (k : ℕ) :
    ∃ y : ℕ → Vel d, Tendsto y atTop (𝓝 0) ∧
      Tracks (fun n => shiftCost (u n) (y n)) (fun n => 2^k*shiftCost (u n) (x n)) := by
  induction k with
  | zero =>
    refine ⟨x,hx,?_⟩
    simp only [pow_zero,one_mul]; exact Tracks.refl _
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih
    choose z hz ho using fun n => normalVector hd (y n) (norm_nonneg (y n))
    have ht : Tendsto z atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [hz]
      exact tendsto_zero_iff_norm_tendsto_zero.mp hy
    have hh := mixed_radial hu hb hv hc hp hs hy ht (fun n => (hz n).symm)
    have hk := mixed_perp hu hb hv hc hp hs hy ht ho
    refine ⟨fun n => y n+z n,by simpa using hy.add ht,?_⟩
    apply (hk.trans (he.add (hh.symm.trans he))).congr (fun _ => rfl)
    intro n
    ring

lemma translate_failure (h : ¬ TranslateSmall u) :
    ∃ (ε : ℝ) (g : ℕ → ℕ) (x : ℕ → Vel d), 0 < ε ∧ Tendsto g atTop atTop ∧
      Tendsto x atTop (𝓝 0) ∧ ∀ n, ε < shiftCost (u (g n)) (x n) := by
  unfold TranslateSmall at h
  push Not at h
  obtain ⟨ε,he,h⟩ := h
  have hh (k : ℕ) : ∃ n ≥ k, ∃ x, ‖x‖ ≤ (1:ℝ)/(k+1) ∧ ε < shiftCost (u n) x := by
    have hu := h (1/(k+1)) (by positivity)
    rw [not_eventually] at hu
    obtain ⟨i,hi,hx⟩ := frequently_atTop.mp hu k
    push Not at hx
    exact ⟨i,hi,hx⟩
  choose g hg x hx he' using hh
  refine ⟨ε,g,x,he,tendsto_atTop_mono hg tendsto_id,?_,he'⟩
  exact squeeze_zero_norm hx tendsto_one_div_add_atTop_nhds_zero_nat

theorem translate_mixed (hd : 2 ≤ d) (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (hv : SqInt v) (hc : Continuous v) (hp : 0 < mass2 v)
    (hs : SpinClose (fun n => variation (u n) v)) : TranslateSmall u := by
  by_contra h
  obtain ⟨ε,g,x,he,hg,hx,hb'⟩ := translate_failure h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((4*M+1)/ε) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ he] at hk
  have hs' : SpinClose (fun n => variation (u (g n)) v) :=
    fun δ hδ => hg.eventually (hs δ hδ)
  obtain ⟨y,hy,ht⟩ := mixed_grow hd (u:=u ∘ g) (fun n => hu _) (fun n => hb _) hv hc hp hs' hx k
  obtain ⟨n,hn⟩ := ((show Tendsto _ _ _ from ht).eventually
    (lt_mem_nhds (by norm_num : (-1:ℝ)<0))).exists
  change -1 < shiftCost (u (g n)) (y n) - 2^k * shiftCost (u (g n)) (x n) at hn
  have hmax := mass2_sub_le ((hu (g n)).slide (y n)) (hu (g n))
  rw [mass2_slide] at hmax
  have hlow := mul_lt_mul_of_pos_left (hb' n) (by positivity : (0:ℝ)<2^k)
  unfold shiftCost at *
  linarith [hb (g n)]

end P23081.V3

