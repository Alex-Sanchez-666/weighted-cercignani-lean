import ProductIteration
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def GoodShift (u : Vel d → ℝ) (a r : ℝ) :=
  ∃ y : Vel d, r ≤ ‖y‖ ∧ a ≤ corr u y

def TranslateSmall (u : ℕ → Vel d → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ x : Vel d, ‖x‖ ≤ r →
    mass2 (slide x (u n)-u n) ≤ ε

variable {a r ε : ℝ}

lemma amplify_steps (ha : 0 < a) (he : 0 < ε) :
    ∃ m : ℕ, (1 - min (ε/2) 1)^(2^m) < a/2 := by
  have hn : 0 ≤ 1-min (ε/2) 1 := sub_nonneg.mpr (min_le_right _ _)
  have ht : 1-min (ε/2) 1 < 1 := sub_lt_self _ (lt_min (by positivity) zero_lt_one)
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hn ht).eventually
    (gt_mem_nhds (half_pos ha))).exists
  exact ⟨m,lt_of_le_of_lt (pow_le_pow_of_le_one hn ht.le (Nat.lt_two_pow_self).le) hm⟩

lemma amplify (hd : 2 ≤ d) (ha : 0 < a) (hr : 0 < r) (he : 0 < ε) :
    ∃ δ s : ℝ, δ ∈ Ioc (0:ℝ) 1 ∧ 0 < s ∧
    ∀ u : Vel d → ℝ, SqInt u → mass2 u = 1 → GoodShift u a r → AlmostProduct (corr u) δ →
      ∀ x : Vel d, ‖x‖ ≤ s → mass2 (slide x u-u) ≤ ε := by

  obtain ⟨m,hm⟩ := amplify_steps ha he
  let δ := min 1 (a/2/(5^m+3))
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨by unfold δ; positivity,min_le_left _ _⟩
  have hb := (le_div_iff₀ (by positivity : 0 < (5:ℝ)^m+3)).mp
    (show δ ≤ a/2/(5^m+3) from min_le_right _ _)
  refine ⟨δ,r/2^m,hδ,by positivity,?_⟩
  intro u hu hu' hs hc x hx
  obtain ⟨j,hj,hj'⟩ := hs
  obtain ⟨y,hy,hy'⟩ := hc.iterate hd hδ.1.le x m
  have hh : ‖y‖ ≤ ‖j‖ := hy.trans ((by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hx : (2:ℝ)^m*‖x‖ ≤ r).trans hj)
  have hi := hc.extend hd hh
  rw [hu.translate_diff,hu']
  by_contra! hn
  have he' : corr u x ≤ 1 - min (ε/2) 1 := by linarith [min_le_left (ε/2) 1]
  linarith [pow_le_pow_left₀ (hc.1 x).1 he' (2^m)]

theorem translate_products (hd : 2 ≤ d) {u : ℕ → Vel d → ℝ}
    (hu : ∀ n, SqInt (u n)) (hp : ∀ n x, 0 ≤ u n x) (hm : ∀ n, mass2 (u n) = 1)
    (ha : 0 < a) (hr : 0 < r) (hg : ∀ n, GoodShift (u n) a r)
    (h : SpinClose (fun n => tensor2 (u n) (u n))) : TranslateSmall u := by
  intro ε he
  obtain ⟨δ,s,hδ,hs,hc⟩ := amplify hd ha hr he
  refine ⟨s,hs,?_⟩
  filter_upwards [h.same (fun n => (hu n).tensor (hu n))
    (M:=1) (fun n => by simp [mass2_tensor,hm]) (sq_pos_of_pos hδ.1)] with n hn
  exact hc _ (hu n) (hm n) (hg n) (hn.product ⟨hδ.1.le,hδ.2⟩ (hu n) (hp n) (hm n))

end P23081.V3

