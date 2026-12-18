import PowerCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def drawError (δ : ℝ) (s : ℕ) := s*√((1+excludedCoeff)*δ) + (s:ℝ)^2*δ^2

lemma draw_bernoulli (δ : ℝ) (s n : ℕ) :
    1 - tupleCount δ s n ≤ s*|δ^2*n-1|+(s:ℝ)^2*δ^2 := by
  let y := ((n+1-s : ℕ) : ℝ)
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hl : (n:ℝ)-s ≤ y := by
    rw [sub_le_iff_le_add]
    unfold y
    exact_mod_cast (show n ≤ n+1-s+s by omega)
  have hb := one_add_mul_le_pow (show -2 ≤ δ^2*y-1 by nlinarith [mul_nonneg (sq_nonneg δ) hy]) s
  rw [show 1+(δ^2*y-1) = δ^2*y by ring,mul_pow] at hb
  have hh : y^s ≤ (n.descFactorial s:ℝ) := by
    unfold y
    exact_mod_cast Nat.pow_sub_le_descFactorial n s
  have hh' := hb.trans (mul_le_mul_of_nonneg_left hh (pow_nonneg (sq_nonneg _) _))
  unfold tupleCount
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (s:ℝ)*δ^2 by positivity),
    mul_le_mul_of_nonneg_left (neg_le_abs (δ^2*n-1)) (Nat.cast_nonneg s : (0:ℝ) ≤ _)]

lemma count_deviation (hd : δ ∈ Ioc 0 1) (Q : Measure R3) [IsProbabilityMeasure Q] :
    Integrable (fun z => |δ^2*count z-1|) (initialLaw δ Q) ∧
    (∫ z, |δ^2*count z-1| ∂initialLaw δ Q) ≤ √((1+excludedCoeff)*δ) := by
  have hp := hd.1
  have hi : Integrable count (initialLaw δ Q) :=
    (countObservable Q (by positivity : 0 ≤ (δ^2)⁻¹) (F := fun n => (n:ℝ))
      (fun n => Nat.cast_nonneg _) (firstSum (by positivity) hp.le)).1
  have hj : Integrable (fun z => |δ^2*count z-1|) (initialLaw δ Q) :=
    ((hi.const_mul _).sub (integrable_const _)).abs
  obtain ⟨hk,he⟩ := initialMSE Q hp
  refine ⟨hj,Real.le_sqrt_of_sq_le ?_⟩
  have hx := meanSquareJensen hj (by simpa only [sq_abs] using hk :
    Integrable (fun z => |δ^2*count z-1|^2) (initialLaw δ Q))
  simp only [sq_abs] at hx
  exact (hx.trans he).trans (by nlinarith [hd.2])

end P23081.V3

