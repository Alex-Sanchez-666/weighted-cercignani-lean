import ScaleInitial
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

open scoped Topology

noncomputable def diameterPower : ℝ := 1/128

theorem diameterPowerRange : diameterPower ∈ Ioc 0 1 := by
  norm_num [diameterPower]

theorem diameterRoot (hd : 0 < d) : (d^diameterPower)^128 = d := by
  rw [← rpow_natCast (d^diameterPower) 128, ← rpow_mul hd.le]; norm_num [diameterPower]

theorem diameterSmall (c : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, c*d^diameterPower ≤ b := by
  have ht := (Real.continuousAt_rpow_const 0 diameterPower
    (Or.inr diameterPowerRange.1.le)).tendsto.const_mul c
  simp only [zero_rpow diameterPowerRange.1.ne',mul_zero] at ht
  exact ((ht.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hb)).mono
    fun _ he => he.le

theorem diameterRoom (l : ℝ) (ha : 0 < a) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ PowerRoom l a (d^diameterPower) ∧
      (excludedCoeff+1)*d^diameterPower ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,diameterSmall 1 (by norm_num : (0:ℝ) < (1/1024)^2),
    diameterSmall scaleCoeff zero_lt_one,diameterSmall riskCoeff zero_lt_one,
    diameterSmall 16 (by positivity : 0 < a/2),diameterSmall (scaleLossCoeff l a) zero_lt_one,
    diameterSmall (1/8*tiltCost+16) (by norm_num : (0:ℝ) < 1/16),
    diameterSmall (excludedCoeff+1) zero_lt_one] with d hd h1 h2 h3 h4 h5 h6 h7
  change 0 < d at hd
  exact ⟨hd,⟨⟨by positivity,by simpa using h1⟩,h2,h3,h4,h5,h6⟩,h7⟩
end P23081
