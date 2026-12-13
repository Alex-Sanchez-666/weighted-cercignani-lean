import UnorderedInformation
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {ι : Type} {l : Filter ι} {δ ε : ι → ℝ}

theorem PaperCloud.particles (p : PaperCloud h T r A B c C) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : Tendsto δ l (𝓝[>] 0)) (he : Tendsto ε l (𝓝[>] 0))
    (hs : Tendsto (fun i => (δ i)^diameterPower/(ε i)^2) l (𝓝 0)) :
    Tendsto (fun i => (initialEnsemble h (ε i) (δ i)).real
      (fourReadings (evolve (δ i)) (windowAverage T) t (δ i) (ε i))) l (𝓝 1) := by
  haveI := windowProbability p.time.pos
  have hh : Tendsto (fun i => missRate (ε i) (δ i) diameterPower) l (𝓝 0) := by
    have hv := hs.const_mul (16*((9+4*ballCap)*3^2))
    rw [mul_zero] at hv
    simpa only [missRate,mul_div_assoc,mul_assoc] using hv
  have hu : Tendsto (fun i => 1-4*missRate (ε i) (δ i) diameterPower) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hh.const_mul 4)
  have hev : ∀ᶠ i in l, ε i ∈ Ioc 0 r := he.eventually (Ioc_mem_nhdsGT p.radius.1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_ ?_
  · filter_upwards [hd.eventually smallDiameter,hd.eventually p.uniform,hev] with i hi hj hk
    obtain ⟨u,hw,_⟩ := p.mild _ hk
    have hc := (hj.2.2.2 _ hk u hw).1
    exact hw.evolvedReadings hp hk.1 ht hi.1 diameterPowerRange (windowSupport T)
      (fun r hr => hw.powerPair hp ⟨hr.1.le,hr.2⟩ hi.1.1 hc hi.2.1)
  filter_upwards [hev] with i hi
  obtain ⟨u,hw,_⟩ := p.mild _ hi
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h (ε i) (δ i)) := cloudProb _ (hardNormalized (by positivity) _)
  exact measureReal_le_one

theorem paperGas : ∃ h T r A B c C, GasProfile h ∧ PaperCloud h T r A B c C ∧
    ∃ g : ℝ → GasField, ∀ e ∈ Ioc 0 r, CloudWindow h T e A B (g e) ∧
      gasBudget (g e) T ∈ Icc (c*e^2) (C*e^2) := by
  obtain ⟨h,hp⟩ := gasProfileExists
  obtain ⟨T,r,A,B,c,C,hc⟩ := paperCloudExists hp
  choose! g hg using hc.mild
  exact ⟨h,T,r,A,B,c,C,hp,hc,g,hg⟩
end P23081
