import ScaleRisk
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

theorem scaleLog (h : 0 < z) : -log z ≤ z⁻¹ := by
  have hh := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hh
  linarith

theorem scaleTail (h : 0 < z) (hc : (c+16)*z ≤ b) :
    c*z⁻¹-b*(z⁻¹)^2 ≤ log (z^16) := by
  rw [log_pow,show (↑(16:ℕ):ℝ) = 16 by norm_num]
  calc
    _ ≤ c*z⁻¹-((c+16)*z)*(z⁻¹)^2 := by gcongr
    _ = -16*z⁻¹ := by field_simp; ring
    _ ≤ _ := by linarith [scaleLog h]

theorem scaleExp (h : 0 < z) (hc : (c+16)*z ≤ b) :
    exp (c*z⁻¹-b*(z⁻¹)^2) ≤ z^16 := by
  exact (exp_le_exp.mpr (scaleTail h hc)).trans_eq (exp_log (by positivity))

noncomputable def scaleLossCoeff (l a : ℝ) :=
  1 + (excludedCoeff+(a-log l)⁻¹) + spatialRadius*(4+4*treeRate)

theorem scaleLoss (hz : z ∈ Ioc 0 1) (hn : (N:ℝ) ≤ z⁻¹)
    (hl : log l < a) (ha : 16*z ≤ a/2) (hc : scaleLossCoeff l a*z ≤ 1) :
    gapLoss (z^128) l a (z^48) (z^72) z⁻¹ (z^16) N ≤ z^13 := by
  have h := hz.1
  have he := excludedPos
  have hr := treeRateNonneg
  have hp := zero_lt_one.trans_le spatialRadiusOne
  have hg := sub_pos.mpr hl
  have ht := scaleExp (c := 0) (b := a-a/2) h (by linarith)
  rw [zero_mul,zero_sub,← neg_mul] at ht
  unfold gapLoss
  calc
    _ ≤ z^16 + (z⁻¹*excludedCoeff*z^128 + (z⁻¹*z^128)*(a-log l)⁻¹) +
        (z⁻¹)^2*spatialRadius * (4*z^16 + treeRate * ((z⁻¹)^2*(4*z^72/z^48))) := by gcongr
    _ = z^16 + (excludedCoeff+(a-log l)⁻¹)*z^127 +
        spatialRadius*(4*z^14+4*treeRate*z^20) := by field_simp
    _ ≤ z^14 + (excludedCoeff+(a-log l)⁻¹)*z^14 +
        spatialRadius*(4*z^14+4*treeRate*z^14) := by
      have h1 := pow_le_pow_of_le_one h.le hz.2 (by decide : 14 ≤ 16)
      have h2 := pow_le_pow_of_le_one h.le hz.2 (by decide : 14 ≤ 127)
      have h3 := pow_le_pow_of_le_one h.le hz.2 (by decide : 14 ≤ 20)
      gcongr
    _ = scaleLossCoeff l a*z*z^13 := by unfold scaleLossCoeff; ring
    _ ≤ z^13 := by simpa using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ z^13)
end P23081
