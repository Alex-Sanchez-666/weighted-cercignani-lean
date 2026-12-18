import InstantEnergy
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace TimeMesh
variable {a b x : ℝ} {n i j : ℕ}

def tick (a b : ℝ) (n : ℕ) := (b-a)/((n:ℝ)+1)
def edge (a b : ℝ) (n i : ℕ) := a + i*tick a b n
def span (a b : ℝ) (n i : ℕ) := Ioc (edge a b n i) (edge a b n (i+1))

lemma width (h : a < b) (n : ℕ) : 0 < tick a b n :=
  div_pos (sub_pos.mpr h) (by positivity)

@[simp] lemma start (a b : ℝ) (n : ℕ) : edge a b n 0 = a := by simp [edge]
@[simp] lemma finish (a b : ℝ) (n : ℕ) : edge a b n (n+1) = b := by
  rw [edge,tick,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
  ring

lemma step (a b : ℝ) (n i : ℕ) : edge a b n (i+1) - edge a b n i = tick a b n := by
  simp only [edge,Nat.cast_add,Nat.cast_one]; ring

lemma mono (h : a < b) (n : ℕ) : StrictMono (edge a b n) := by
  exact strictMono_nat_of_lt_succ fun i => sub_pos.mp (by rw [step]; exact width h n)

lemma bounds (h : a < b) (hi : i ∈ Finset.range (n+1)) :
    a ≤ edge a b n i ∧ edge a b n (i+1) ≤ b := by
  rw [Finset.mem_range] at hi
  exact ⟨by simpa using (mono h n).monotone (Nat.zero_le i),
    by simpa using (mono h n).monotone (Nat.succ_le_of_lt hi)⟩

lemma inside (h : a < b) (hi : i ∈ Finset.range (n+1)) : span a b n i ⊆ Ioc a b :=
  Ioc_subset_Ioc (bounds h hi).1 (bounds h hi).2

lemma separate (h : a < b) (n : ℕ) (hij : i ≠ j) :
    Disjoint (span a b n i) (span a b n j) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx,hy⟩ ⟨hw,hz⟩
  rcases lt_or_gt_of_ne hij with hij|hij
  · exact (not_lt.mpr (hy.trans ((mono h n).monotone (Nat.succ_le_of_lt hij)))) hw
  · exact (not_lt.mpr (hz.trans ((mono h n).monotone (Nat.succ_le_of_lt hij)))) hx

lemma cover (_h : a < b) (n : ℕ) (hx : x ∈ Ioc a b) :
    ∃ i ∈ Finset.range (n+1), x ∈ span a b n i := by
  have hz : x ≤ edge a b n (n+1) := by simpa using hx.2
  have he : ∃ i, x ≤ edge a b n (i+1) := ⟨n,hz⟩
  refine ⟨Nat.find he,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' he hz)),?_,
    Nat.find_spec he⟩
  cases hi : Nat.find he with
  | zero => simpa using hx.1
  | succ k =>
    exact lt_of_not_ge (Nat.find_min he (show k < Nat.find he by omega))

lemma shrinks (a b : ℝ) : Tendsto (tick a b) atTop (𝓝 0) := by
  simpa [tick,← mul_div_assoc] using
    (tendsto_const_nhds (x:=b-a)).mul tendsto_one_div_add_atTop_nhds_zero_nat

end TimeMesh

end P23081.V3

