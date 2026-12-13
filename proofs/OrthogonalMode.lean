import ModeGram
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

def Projects (u : R3 → ℝ) (a : Coeff) :=
  ∀ b, (∫ x, M x*(u x-mode a x)*mode b x) = 0

theorem modeGramBijective : Function.Bijective modeGram := by
  have hi : Function.Injective modeGram := by
    apply (injective_iff_map_eq_zero modeGram).mpr
    intro a ha
    by_contra hn
    have he : energy 0 (mode a) = 0 := by
      have hu : (∫ x, M x*mode a x*mode a x) = 0 := DFunLike.congr_fun ha a
      simpa only [energy,rpow_zero,mul_one,sq,← mul_assoc] using hu
    exact (modePos hn).ne' he
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

theorem orthogonalMode {u : R3 → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    ∃! a, Projects u a := by
  have hm := compactFinite hu hc
  have he (a : Coeff) : Projects u a ↔ modeGram a = testingDual hm := by
    unfold Projects
    rw [LinearMap.ext_iff]
    apply forall_congr'
    intro b
    change (∫ x, M x*(u x-mode a x)*mode b x) = 0 ↔
      (∫ x, M x*mode a x*mode b x) = ∫ x, M x*u x*mode b x
    simp only [mul_sub,sub_mul,integral_sub (hm b) (gramFinite a b),sub_eq_zero]
    exact eq_comm
  obtain ⟨a,ha⟩ := modeGramBijective.2 (testingDual hm)
  exact ⟨a,(he a).mpr ha,fun b hb => modeGramBijective.1 (((he b).mp hb).trans ha.symm)⟩
end P23081
