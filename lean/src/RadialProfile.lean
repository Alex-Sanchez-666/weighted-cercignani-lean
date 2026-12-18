import GasBath
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def dyad (P : ℝ → ℝ) (C : ℝ) :=
  ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x ≤ 2*y → y ≤ 2*x → P x ≤ C * P y

structure Profile (P : ℝ → ℝ) : Prop where
  meas : Measurable P
  pos : ∀ x : ℝ, 1 ≤ x → 0 < P x
  comp : ∃ C : ℝ, 1 ≤ C ∧ dyad P C

variable {P : ℝ → ℝ} {C x y : ℝ}

theorem dyad.pow (h : dyad P C) (hC : 1 ≤ C) (n : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ 2^n * y) (hyx : y ≤ 2^n * x) :
    P x ≤ C^n * P y := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul] at *
    exact (congrArg P (le_antisymm hxy hyx)).le
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hxy hyx
    rw [pow_succ',mul_assoc]
    have hn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hp : 0 ≤ C := by linarith
    rcases le_total x y with h₁|h₁
    · let z := min (2*x) y
      have hxz : x ≤ z := le_min (by linarith) h₁
      have hzy : z ≤ y := min_le_right _ _
      have hz := hx.trans hxz
      refine (h x z hx hz (by linarith) (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_left (ih hz ?_ ?_) hp)
      · nlinarith
      · unfold z
        rw [mul_min_of_nonneg _ _ (by positivity)]
        exact le_min (by linarith) (by nlinarith)
    · let z := max (x/2) y
      have hxz : z ≤ x := max_le (by linarith) h₁
      have hzy : y ≤ z := le_max_right _ _
      have hz := hy.trans hzy
      refine (h x z hx hz (by linarith [show x/2 ≤ z from le_max_left _ _]) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (ih hz ?_ ?_) hp)
      · exact max_le (by linarith) (by nlinarith)
      · nlinarith

theorem Profile.polynomial (h : Profile P) :
    ∃ N : ℕ, ∀ x y, 1 ≤ x → 1 ≤ y →
      P x ≤ (2 * max (x/y) (y/x))^N * P y := by
  obtain ⟨C,hC,hc⟩ := h.comp
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨N,?_⟩
  intro x y hx hy
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have ht : 1 ≤ max (x/y) (y/x) := by
    rcases le_total y x with h|h
    · exact ((one_le_div hy').mpr h).trans (le_max_left _ _)
    · exact ((one_le_div hx').mpr h).trans (le_max_right _ _)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ)<2)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn'
  refine (hc.pow hC (n+1) hx hy ((div_lt_iff₀ hy').mp ha).le
    ((div_lt_iff₀ hx').mp hb).le).trans ?_
  apply mul_le_mul_of_nonneg_right _ (h.pos _ hy).le
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ C) hN.le (n+1)).trans ?_
  rw [← pow_mul,Nat.mul_comm,pow_mul,pow_succ' 2 n]
  exact pow_le_pow_left₀ (by positivity) (by gcongr) _

end P23081.V3

