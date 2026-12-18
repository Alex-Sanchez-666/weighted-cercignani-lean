import RawDraw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def nextCost (δ : ℝ) (n : ℕ) :=
  probN (δ^2)⁻¹ δ (n+1) + excludedCoeff*δ*probN (δ^2)⁻¹ δ n

lemma next_nonneg (hd : 0 < δ) (n : ℕ) : 0 ≤ nextCost δ n :=
  add_nonneg (probNnonneg _ _ _) (mul_nonneg (mul_nonneg excludedPos.le hd.le) (probNnonneg _ _ _))

lemma next_upper (hd : 0 < δ) (n : ℕ) :
    (δ^2)⁻¹*probN (δ^2)⁻¹ δ n / ((n+1:ℕ):ℝ) ≤ nextCost δ n := by
  have hu := (probNrec (by positivity : 0 ≤ (δ^2)⁻¹) hd.le n).1
  rw [show (δ^2)⁻¹*(excludedCoeff*δ^3) = excludedCoeff*δ by field_simp] at hu
  rw [div_le_iff₀ (by positivity)]
  unfold nextCost
  push_cast at hu ⊢
  linarith [mul_nonneg (mul_nonneg excludedPos.le hd.le) (probNnonneg (δ^2)⁻¹ δ n)]

lemma next_sum (hd : 0 < δ) :
    Summable (nextCost δ) ∧ (∑' n, nextCost δ n) ≤ 1+excludedCoeff*δ := by
  have ha : 0 ≤ (δ^2)⁻¹ := by positivity
  have hi := probNSummable ha δ
  have hj := (summable_nat_add_iff 1).mpr hi
  have hk := hi.mul_left (excludedCoeff*δ)
  refine ⟨hj.add hk,?_⟩
  have he := hi.tsum_eq_zero_add
  unfold nextCost
  rw [hj.tsum_add hk,tsum_mul_left,probNSum ha]
  rw [probNSum ha] at he
  linarith [probNnonneg (δ^2)⁻¹ δ 0]

end P23081.V3

