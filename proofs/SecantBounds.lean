import PrimitiveBounds
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {g D : ℝ → ℝ} {a b ε c : ℝ}

theorem weightedPrimitive (hi : IntegrableOn g (Ioc a b))
    (hj : IntegrableOn (fun t => D t*g t) (Ioc a b))
    (hc : ∀ t ∈ Ioc a b, |c-D t| ≤ ε) :
    |c*(∫ t in Ioc a b, g t)-(∫ t in Ioc a b, D t*g t)| ≤ ε*∫ t in Ioc a b, |g t| := by
  rw [← integral_const_mul,← integral_sub (hi.const_mul c) hj,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae ((hi.const_mul c).sub hj).abs
    (hi.abs.const_mul ε) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change |c*g t-D t*g t| ≤ ε*|g t|
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hc t ht) (abs_nonneg _)

theorem entropySecant (ha : 0 < a) (hb : 0 < b) :
    (1+log a)*(b-a) ≤ b*log b-a*log a ∧ b*log b-a*log a ≤ (1+log b)*(b-a) := by
  have h₁ := gapNonneg hb.le ha
  have h₂ := gapNonneg ha.le hb
  rw [entropyGap,log_div hb.ne' ha.ne'] at h₁
  rw [entropyGap,log_div ha.ne' hb.ne'] at h₂
  constructor <;> linarith

theorem secantVariation {T δ : ℝ} {f Φ : ℝ → ℝ}
    (hi : IntegrableOn g (Ioc 0 T)) (hj : IntegrableOn (fun t => D t*g t) (Ioc 0 T))
    (hf : ∀ x ∈ Icc 0 T, f x = f 0 + primitive g x)
    (hu : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y < δ → dist (D x) (D y) < ε)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hs : b-a < δ)
    (he : D a*(f b-f a) ≤ Φ b-Φ a ∧ Φ b-Φ a ≤ D b*(f b-f a)) :
    |(Φ b-primitive (fun t => D t*g t) b) - (Φ a-primitive (fun t => D t*g t) a)| ≤
      ε*primitive (fun t => |g t|) b - ε*primitive (fun t => |g t|) a := by
  have h₀ : a ∈ Icc 0 T := ⟨ha,hab.trans hb⟩
  have h₁ : b ∈ Icc 0 T := ⟨ha.trans hab,hb⟩
  have hx : f b-f a = ∫ t in Ioc a b, g t := by
    rw [hf b h₁,hf a h₀,add_sub_add_left_eq_sub,primitiveSub hi ha hab hb]
  have hbound (x : ℝ) (h : x ∈ Icc a b) :=
    weightedPrimitive (hi.mono_set (Ioc_subset_Ioc ha hb)) (hj.mono_set (Ioc_subset_Ioc ha hb))
      (c := D x) (ε := ε) (fun t ht => by
        rw [← Real.dist_eq]
        apply (hu x (Icc_subset_Icc ha hb h) t ⟨ha.trans ht.1.le,ht.2.trans hb⟩ _).le
        rw [Real.dist_eq,abs_lt]; constructor <;> linarith [h.1,h.2,ht.1,ht.2])
  rw [hx] at he
  rw [← mul_sub,primitiveSub hi.abs ha hab hb]
  have hv := primitiveSub hj ha hab hb
  exact abs_le.mpr ⟨by linarith [he.1,(abs_le.mp (hbound a ⟨le_rfl,hab⟩)).1],
    by linarith [he.2,(abs_le.mp (hbound b ⟨hab,le_rfl⟩)).2]⟩
end P23081
