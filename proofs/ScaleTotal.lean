import ScaleDepth
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}
open Metric
variable {z : ℝ}

theorem scaleMass (hz : z ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log (z^128)|)
    (ha : 0 ≤ a) (hb : 256*a*tiltCost ≤ 1) :
    exp (s*(2*a*tiltCost)) ≤ z⁻¹ := by
  rw [← exp_log (inv_pos.mpr hz.1),exp_le_exp,log_inv]
  rw [scaleAbs hz] at hs
  have := tiltCostNonneg
  have hi := mul_le_mul_of_nonneg_right hb (neg_nonneg.mpr (log_nonpos hz.1.le hz.2))
  linarith only [hi,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2*a*tiltCost)]

theorem scaleTotal (hz : z ∈ Ioc 0 (1/16:ℝ))
    (hg : 0 ≤ H) (hu : H ≤ 3*z^13) (hr : 0 ≤ K) (hk : K ≤ z^20)
    (hs : (s:ℝ) ≤ z⁻¹) (hm : exp (s*(2*a*tiltCost)) ≤ z⁻¹)
    (ha : a ≤ 1/32) (ht : (1/8*tiltCost+16)*z ≤ 1/16) :
    2*((H+(s:ℝ)^2*K)*exp (s*(2*a*tiltCost)) +
      exp (s*((1/8)*tiltCost)-(1/8-2*a)*(z⁻¹)^2)) ≤ z := by
  have h := hz.1
  have h1 : z ≤ 1 := by linarith [hz.2]
  have := tiltCostNonneg
  have he := scaleExp (c := 1/8*tiltCost) (b := 1/8-2*a) h (by linarith)
  rw [mul_comm (1/8*tiltCost) z⁻¹] at he
  have hh : exp (s*((1/8)*tiltCost)-(1/8-2*a)*(z⁻¹)^2) ≤ z^16 := by
    refine le_trans (exp_le_exp.mpr ?_) he
    gcongr
  calc
    _ ≤ 2*((3*z^13+(z⁻¹)^2*z^20)*z⁻¹+z^16) := by gcongr
    _ = 2*(3*z^12+z^17+z^16) := by field_simp
    _ ≤ 2*(3*z^2+z^2+z^2) := by
      have h2 := pow_le_pow_of_le_one h.le h1 (by decide : 2 ≤ 12)
      have h3 := pow_le_pow_of_le_one h.le h1 (by decide : 2 ≤ 17)
      have h4 := pow_le_pow_of_le_one h.le h1 (by decide : 2 ≤ 16)
      gcongr
    _ ≤ z := by nlinarith [hz.2]
end P23081
