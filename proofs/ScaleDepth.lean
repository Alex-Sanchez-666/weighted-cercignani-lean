import ScaleTail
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

noncomputable def scaleDepth (d : ℝ) := ⌈|log d|⌉₊

theorem scaleAbs (hz : z ∈ Ioc 0 1) : |log (z^128)| = 128*(-log z) := by
  rw [abs_of_nonpos (log_nonpos (by exact pow_nonneg hz.1.le _) (pow_le_one₀ hz.1.le hz.2)),
    log_pow]
  push_cast
  ring

theorem scaleDepthBound (hz : z ∈ Ioc 0 ((1/1024:ℝ)^2)) :
    (↑(2*scaleDepth (z^128)):ℝ) ≤ z⁻¹ := by
  have h := hz.1
  have hs := sqrt_pos.mpr h
  have hi : √z ≤ 1/1024 := by
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num,hz.2⟩)
  have hh := scaleLog hs
  rw [log_sqrt h.le] at hh
  have hk := Nat.ceil_lt_add_one (abs_nonneg (log (z^128)))
  rw [scaleAbs ⟨h,by linarith [hz.2]⟩] at hk
  unfold scaleDepth
  rw [scaleAbs ⟨h,by linarith [hz.2]⟩]
  push_cast
  have hu := (le_inv_comm₀ (by norm_num : (0:ℝ) < 1024) hs).mpr
    (show √z ≤ (1024:ℝ)⁻¹ by linarith)
  calc
    _ ≤ 1024*(√z)⁻¹ := by linarith
    _ ≤ (√z)⁻¹*(√z)⁻¹ := by gcongr
    _ = z⁻¹ := by rw [← sq, inv_pow,sq_sqrt h.le]

theorem scaleRemainder (hz : z ∈ Ioc 0 1) :
    (1/2:ℝ)^scaleDepth (z^128) ≤ z^16 := by
  have h := hz.1
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  have hk : |log (z^128)| ≤ (scaleDepth (z^128):ℝ) := Nat.le_ceil _
  rw [scaleAbs hz] at hk
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (scaleDepth (z^128))),
    log_nonpos h.le hz.2]
end P23081
