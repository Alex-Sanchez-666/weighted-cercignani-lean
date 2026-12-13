import ReviewLimits
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}



theorem PaperCloud.uniformTwoScores (p : PaperCloud h T r A B c C) (hp : GasProfile h)
    : ∃ b D : ℝ, 0 < b ∧ b < D ∧ ∀ {ι : Type} {l : Filter ι} {δ ε : ι → ℝ} {g : ι → GasField},
    JointScale l δ ε →
    (∀ᶠ i in l, CloudWindow h T (ε i) A B (g i) ∧
      gasBudget (g i) T ∈ Icc (c*(ε i)^2) (C*(ε i)^2)) →
      Tendsto (fun i => (initialEnsemble h (ε i) (δ i)).real
        (compared h (g i) (ε i) (δ i) T b D)) l (𝓝 1) ∧
    ∀ η : ℝ, 0 < η → Tendsto (fun i => (initialEnsemble h 0 (δ i)).real
      {z | ∃ a, (a = slowScore ∨ a = fastScore) ∧ η*ε i ≤ |speedReading a (δ i) T z|}) l (𝓝 0) := by
  refine ⟨c/8,16*(C+c),by linarith [p.lower],by linarith [p.lower,p.upper],?_⟩
  intro ι l δ ε g hj hg
  have hev : ∀ᶠ i in l, ε i ∈ Ioc 0 r :=
    hj.2.1.eventually (Ioc_mem_nhdsGT p.radius.1)
  constructor
  · have hu := tendsto_const_nhds (x := (1:ℝ)) (f := l) |>.sub (hj.noise (η := 1/4) (by norm_num))
    rw [sub_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_ ?_
    · filter_upwards [hev,hg,hj.1.eventually p.uniform,hj.small p.lower] with i he hf hd hs
      obtain ⟨hc,hi,_⟩ := hd.2.2.2 _ he _ hf.1
      haveI := hf.1.prepared hp
      haveI : IsProbabilityMeasure (initialEnsemble h (ε i) (δ i)) := cloudProb _ (hardNormalized (by positivity) _)
      have hn := hf.1.noisyBound hp hd.1 hd.2.1 hc (mul_pos (by norm_num : (0:ℝ)<1/4) he.1)
      have hm := (measureReal_mono (hf.1.comparison he.1 p.lower p.upper hf.2 hi hs)).trans hn
      have ht := measureReal_union_le (μ := initialEnsemble h (ε i) (δ i))
        (compared h (g i) (ε i) (δ i) T (c/8) (16*(C+c)))
        ((compared h (g i) (ε i) (δ i) T (c/8) (16*(C+c)))ᶜ)
      rw [union_compl_self,measureReal_univ_eq_one] at ht
      exact sub_le_iff_le_add.mpr (ht.trans (add_le_add le_rfl hm))
    filter_upwards [hg] with i hf
    haveI := hf.1.prepared hp
    haveI : IsProbabilityMeasure (initialEnsemble h (ε i) (δ i)) := cloudProb _ (hardNormalized (by positivity) _)
    exact measureReal_le_one
  intro η hη
  obtain ⟨K,hw⟩ := referenceWindow hp p.time
  refine squeeze_zero' (Eventually.of_forall fun i => measureReal_nonneg) ?_ (hj.noise hη)
  filter_upwards [hev,hj.1.eventually p.uniform] with i he hd
  simpa [noisy,signalCurve,signal] using hw.noisyBound hp hd.1 hd.2.1 hd.2.2.1 (mul_pos hη he.1)
end P23081
