import ModeFailure
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology
open scoped ContDiff NNReal
variable {K : Kernel} {k : ℝ}

def TailEstimate (K : Kernel) (k : ℝ) : Prop :=
  ∃ S : Set R3, IsCompact S ∧ ∃ B : ℝ, 0 < B ∧
    ∀ g : R3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ a : Coeff,
      energy k (g-mode a) ≤ B*(quadraticForm K g + ∫ x in S, (g x-mode a x)^2)

theorem spectralOfTail (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (he : TailEstimate K k) : Spectral K k := by
  by_contra hn
  choose f a hf ht hu hq hb using
    (fun n : ℕ => modeFailure hk hn (by positivity : 0 < 1/((n:ℝ)+1)))
  have hl (n : ℕ) : ∃ C : ℝ≥0, LipschitzWith C (f n) :=
    ContDiff.lipschitzWith_of_hasCompactSupport (ht n) (hf n) (by simp)
  have hv : Tendsto (fun n => quadraticForm K (f n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => formNonneg _ _) (fun n => (hq n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,hφ,b,hh⟩ := localRigidity hk hl hu hv
  obtain ⟨S,hS,B,_,hB⟩ := he
  have hm := ((hv.comp hφ.tendsto_atTop).add (hh S hS)).const_mul B
  rw [add_zero,mul_zero] at hm
  have hz : (1:ℝ)/2 ≤ 0 := by
    apply ge_of_tendsto hm
    filter_upwards with n
    have hi := (hb (φ n) (a (φ n)+b)).trans
      (hB _ (hf (φ n)) (ht (φ n)) (a (φ n)+b))
    simpa only [modeSum,sub_add_eq_sub_sub,Function.comp_apply,Pi.sub_apply] using hi
  norm_num at hz
end P23081
