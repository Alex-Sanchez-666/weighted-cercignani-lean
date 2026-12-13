import Obstruction
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {K : Kernel} {ν q m L : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ℝ → V}

theorem thresholdNecessary (ha : AngularGrowth K ν) (hn : 0 ≤ ν)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (hA : ContinuousOn A (Ioi 0))
    (h : Controls K m L q (profiles A)) : q ≤ K.γ + ν := by
  by_contra! hq
  obtain ⟨c,hc,hb⟩ := necessary hm hm' hl h
  obtain ⟨g,hs,ht,hp,hf,hg⟩ := obstruction ha hn hq hA (half_pos hc)
  exact hg.not_ge (hb g hs ht hp hf)

theorem physicalNecessary (ha : AngularGrowth K ν) (hn : 0 ≤ ν)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p →
      c * E q p ≤ D K (fun x => M x * p x)) : q ≤ K.γ + ν := by
  obtain ⟨c,hc,hb⟩ := h
  exact thresholdNecessary (q := q) ha hn hm hm' hl
    (continuousOn_const (c := (0:ℝ))) ⟨c,hc,fun p hp hf _ => hb p hp hf⟩

theorem physicalThreshold (ha : AngularGrowth K ν) (hn : 0 ≤ ν)
    (hK : Spectral K (K.γ + ν)) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) :
    (∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p →
      c * E q p ≤ D K (fun x => M x * p x)) ↔ q ≤ K.γ + ν :=
  ⟨physicalNecessary ha hn hm hm' hl,fun hq => nonlinearLower hK hq hm hl⟩

theorem profileThreshold (ha : AngularGrowth K ν) (hn : 0 ≤ ν)
    (hK : Spectral K (K.γ + ν)) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hA : ContinuousOn A (Ioi 0)) : Controls K m L q (profiles A) ↔ q ≤ K.γ + ν := by
  refine ⟨thresholdNecessary ha hn hm hm' hl hA,fun hq => ?_⟩
  obtain ⟨c,hc,hb⟩ := nonlinearLower hK hq hm hl
  exact ⟨c,hc,fun p hp hf _ => hb p hp hf⟩

theorem rawThreshold (ha : AngularGrowth K ν) (hn : 0 ≤ ν)
    (hK : Spectral K (K.γ + ν)) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hA : AnalyticOnNhd ℝ A (Ioi 0))
    (mass : represented A (fun _ => 1)) (kin : represented A (fun r => r^2)) :
    ControlsRaw K m L q (profiles A) ↔ represented A (powerW q) ∧ q ≤ K.γ + ν := by
  rw [rawCriterion hm hm' hl hA mass kin,profileThreshold ha hn hK hm hm' hl hA.continuousOn]
end P23081
