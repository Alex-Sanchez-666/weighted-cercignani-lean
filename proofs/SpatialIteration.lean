import SpatialRows
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {D : TreeDomain}

def SpatialStep (D : TreeDomain) (p : TreeField) (d l U : ℝ) :=
  ∀ s t, t ∈ Icc 0 U → ∀ x ∈ D s t,
    |p s t x| ≤ spatialBase l t x ∨
    ∃ Y : ℝ → GasTuple s,
      |p s t x| ≤ spatialBase l t x + |fluxAlong d t Y p| ∧
      (∀ᵐ r ∂volume.restrict (Ioc 0 t), treeEnergy (Y r) = treeEnergy x ∧
        spatialBase l r (Y r) ≤ spatialBase l t x ∧
        ∀ i, ∀ᵐ w, ∀ᵐ n ∂surface, attachParticle d (Y r) i w n ∈ D (s+1) r)

def BlendedBound (D : TreeDomain) (p : TreeField) (l U M : ℝ) :=
  ∀ s t, t ∈ Icc 0 U → ∀ x ∈ D s t,
    |p s t x| ≤ growing (blended l M t x) (treeEnergy x) t

theorem SpatialStep.halve (ha : SpatialStep D p d l U) (hd : 0 ≤ d) (hl : l ∈ Icc 0 (3/2:ℝ))
    (hu : U ≤ spatialWindow) (hm : 0 ≤ M) (hb : BlendedBound D p l U M) :
    BlendedBound D p l U (M/2) := by
  intro s t ht x hx
  have he := treeEnergyNonneg x
  have hs := spatialNonneg hl.1 t x
  have hM := mul_nonneg hm (broadNonneg x)
  rcases ha s t ht x hx with h | ⟨Y,h,hy⟩
  · exact h.trans ((le_add_of_nonneg_right (mul_nonneg (div_nonneg hm (by norm_num : (0:ℝ) ≤ 2)) (broadNonneg x))).trans
      (growingLower (blendedNonneg hl.1 (div_nonneg hm (by norm_num : (0:ℝ) ≤ 2)) t x) he ht.1))
  have hh : |fluxAlong d t Y p| ≤ (growing (blended l M t x) (treeEnergy x) t - blended l M t x)/2 := by
    apply spatialIntegral (blendedNonneg hl.1 hm _ _) he ht.1
    filter_upwards [hy,ae_restrict_mem measurableSet_Ioc] with r hr h₁
    have h₂ : r ∈ Icc 0 U := ⟨h₁.1.le,h₁.2.trans ht.2⟩
    have hj : blended l M r (Y r) ≤ blended l M t x := by
      unfold blended broadBase
      rw [hr.1]
      exact add_le_add hr.2.1 le_rfl
    rw [← hr.1]
    refine (spatialSigned (x := Y r) (p := p) hd ⟨h₂.1,h₂.2.trans hu⟩ hl hm ?_).trans ?_
    · exact fun i => (hr.2.2 i).mono fun w hw => hw.mono fun n hn => hb _ _ h₂ _ hn
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj (exp_pos _).le)
        (zero_le_one.trans spatialRadiusOne)) (treeEnergyNonneg _)) treeRateNonneg
  refine h.trans ((add_le_add le_rfl hh).trans ?_)
  have hd' := growingLower hs he ht.1
  unfold growing blended
  unfold growing at hd'
  linarith

theorem SpatialStep.limit (ha : SpatialStep D p d l U) (hd : 0 ≤ d) (hl : l ∈ Icc 0 (3/2:ℝ))
    (hu : U ≤ spatialWindow) (hb : TreeBound D p spatialRadius spatialSlope U 1)
    (ht : t ∈ Icc 0 U) (hx : x ∈ D s t) :
    |p s t x| ≤ growing (spatialBase l t x) (treeEnergy x) t := by
  have hi (k : ℕ) : BlendedBound D p l U ((1/2:ℝ)^k) := by
    induction k with
    | zero =>
      intro s t ht x hx
      rw [pow_zero]
      refine (hb s t ht x hx).trans ?_
      rw [one_mul,← broadGrowing]
      unfold growing blended
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (spatialNonneg hl.1 _ _)) (exp_pos _).le
    | succ k ih =>
      rw [pow_succ,mul_one_div]
      exact ha.halve hd hl hu (by positivity) ih
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hw := (tendsto_const_nhds (x := spatialBase l t x) |>.add
    (hv.mul_const (broadBase x))).mul_const (exp (spatialSlope*t*treeEnergy x))
  simpa [growing] using le_of_tendsto_of_tendsto tendsto_const_nhds hw
    (Eventually.of_forall fun k => hi k s t ht x hx)
end P23081
