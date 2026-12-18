import MeanPair
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology
variable {f : ℕ → R3 → ℝ} {u : R3 → ℝ}

theorem jumpDifferences (L : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℝ) :
    fixedJump L g = fun p =>
      (g (scatterMap L p).1 - g p.1) - (g p.2 - g (scatterMap L p).2) := by
  funext p
  rcases p with ⟨x,y⟩
  rw [fixedAt]
  change _ = (g (spinAt (spinPlus L) x y)-g x) - (g y-g (spinAt (spinMinus L) x y))
  ring

theorem meanJump (hf : ∀ n, Continuous (f n)) (hu : Continuous u)
    (h : ∀ S, IsCompact S → MeanLimit S f u) (L : R3 ≃ₗᵢ[ℝ] R3)
    {S : Set SpinDomain} (hs : IsCompact S) :
    MeanLimit S (fun n => fixedJump L (f n)) (fixedJump L u) := by
  have hd := (scatterMap L).continuous_of_finiteDimensional
  obtain ⟨h1,h2⟩ := meanPair hf hu h hs
  obtain ⟨h3,h4⟩ := meanPair hf hu h (hs.image hd)
  have ha := MeanLimit.transform _ (scatterInjective L) hs
    (fun n => (hf n).comp continuous_fst) (hu.comp continuous_fst) h3
  have hb := MeanLimit.transform _ (scatterInjective L) hs
    (fun n => (hf n).comp continuous_snd) (hu.comp continuous_snd) h4
  have hc := ha.sub h1 hs (fun n => (hf n).comp hd.fst) (fun n => (hf n).comp continuous_fst)
    (hu.comp hd.fst) (hu.comp continuous_fst)
  have he := h2.sub hb hs (fun n => (hf n).comp continuous_snd) (fun n => (hf n).comp hd.snd)
    (hu.comp continuous_snd) (hu.comp hd.snd)
  simp_rw [jumpDifferences]
  exact hc.sub he hs (fun n => ((hf n).comp hd.fst).sub ((hf n).comp continuous_fst))
    (fun n => ((hf n).comp continuous_snd).sub ((hf n).comp hd.snd))
    ((hu.comp hd.fst).sub (hu.comp continuous_fst)) ((hu.comp continuous_snd).sub (hu.comp hd.snd))
end P23081
