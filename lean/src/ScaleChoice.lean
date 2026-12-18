import ScaleCost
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

theorem scaleChoice (hz : z ∈ Ioc 0 (1/16:ℝ)) (hn : (N:ℝ) ≤ z⁻¹)
    (hc : scaleCoeff*z ≤ 1) (hu : U ≤ spatialWindow) (hl : l ∈ Icc 1 (3/2:ℝ))
    (hr : log l + spatialSlope*U ≤ a/2) (ha : a ∈ Ioc 0 (1/8:ℝ)) :
    IndependentScale (z^128) U l a (z^48) (z^72) z⁻¹ (z^16) N := by
  have h := hz.1
  have h1 : z ≤ 1 := by linarith [hz.2]
  refine ⟨by positivity,hu,hl,hr,ha,by positivity,by positivity,by positivity,?_,?_,
    by positivity,z^24,by positivity,scaleCost ⟨h,h1⟩ hn hc⟩
  · have hh : 4*z^7+2*z^56 < 1 := by
      linarith [hz.2,pow_le_pow_of_le_one h.le h1 (by decide : 1 ≤ 7),
        pow_le_pow_of_le_one h.le h1 (by decide : 1 ≤ 56)]
    have hi := mul_lt_mul_of_pos_left hh (by positivity : 0 < z^120)
    rw [show z^128*(4*z⁻¹) = 4*z^127 by field_simp]
    linarith only [hi]
  · calc
      _ ≤ z⁻¹*z^128 := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = z^127 := by field_simp
      _ ≤ 1 := pow_le_one₀ h.le h1
end P23081
