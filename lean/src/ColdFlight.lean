import ColdOutside
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ H₀ D₀ R S a : ℝ}

lemma cold_flight (hd : 2 ≤ d) (h₀ : 0 < H₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S a : ℝ} {u : Vel d}, ‖u‖ = S → 1 ≤ S → 0 < a → a*S^2 ≤ δ →
      ∃ t : ℝ, Balanced d (d/t^2) S 0 a t ∧ Gas H₀ (trial (cool t) u 0 a t) := by
  haveI : NeZero d := ⟨by omega⟩
  have hi : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let J := massFee d (trialMax d (2^d))
  have hj : 0 ≤ J := zero_le_one.trans (massFee_ge d (by unfold trialMax; positivity))
  let δ := min (min (d/4:ℝ) (1/4)) (H₀/(6+2*J+2*d))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro S a u hu hs ha hδ
  have h₁ := (le_min_iff.mp (le_min_iff.mp hδ).1).1
  have h₂ := (le_min_iff.mp (le_min_iff.mp hδ).1).2
  have h₃ := (le_div_iff₀ (by positivity : 0 < 6+2*J+2*d)).mp (le_min_iff.mp hδ).2
  have hh := le_mul_of_one_le_right ha.le (one_le_pow₀ hs (n:=2))
  obtain ⟨t,ht,ht',he,hlog⟩ := heat_temperature hi le_rfl
    (show 0*(d:ℝ) ≤ 2*a*S^2 by rw [zero_mul]; positivity) (by linarith)
  have hb : Balanced d (d/t^2) S 0 a t := by
    refine ⟨hs,le_rfl,ha,by unfold portion; linarith,ht,ht',?_⟩
    unfold heat portion
    linarith
  have hm : ∀ x : Vel d, cool t x ≤ 2^d := fun x => (cool_upper ht x).trans
    ((mul_le_of_le_one_right (by have := zero_lt_one.trans_le ht; positivity) (maxwell_one x)).trans
      (pow_le_pow_left₀ (zero_le_one.trans ht) ht' d))
  refine ⟨t,hb,hb.in_class (cold_pop ht) hd h₀ hu hm ?_⟩
  change d*log t + J*portion 0 a + heat (d/t^2) S 0 a ≤ H₀
  have hg := div_le_self hi.le (one_le_pow₀ ht (n:=2))
  unfold heat portion
  linarith only [h₃,hlog,mul_le_mul_of_nonneg_left hh hj,
    mul_le_mul_of_nonneg_right hh hi.le,mul_le_mul_of_nonneg_left hg ha.le]

end P23081.V3

