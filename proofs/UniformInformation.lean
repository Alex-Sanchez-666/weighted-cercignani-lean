import ReferenceWindow
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

noncomputable def informationRise (h : R3 → ℝ) (f : GasField) (e d t : ℝ) :=
  informationCost d ((initialEnsemble h e d).map (fun z => evolve d z t)) (gasSection f t) -
    informationCost d (initialEnsemble h e d) (gasSection f 0)

def InformationBounds (h : R3 → ℝ) (f : GasField) (T e d : ℝ) :=
  let J := informationCost d (initialEnsemble h e d) (gasSection f 0)
  0 < J ∧ |J-d/(12*√π)| ≤ exclusionError*d^2 ∧ ∀ t ∈ Icc 0 T,
    |informationRise h f e d t-gasBudget f t| ≤ 2*logTestConst*bridgeScale d diameterPower

theorem CloudWindow.informationBounds (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) (hs : 2 ≤ |log d|) (hc : PhysicalPower f T d) :
    InformationBounds h f T e d := by
  refine ⟨(hw.initialCost hp hd).1,(hw.initialCost hp hd).2,?_⟩
  intro t ht
  exact (hw.seriesInformation hp ht hd diameterPowerRange (hw.closeFromOne hp hd.1 ht
    (hc t ht 1 (by push_cast; linarith)))).2.2

structure PaperCloud (h : R3 → ℝ) (T r A B c C : ℝ) : Prop where
  time : GasTime T
  radius : r ∈ Ioc 0 1
  lower : 0 < c
  upper : 0 < C
  mild : ∀ e ∈ Ioc 0 r, ∃ f, CloudWindow h T e A B f ∧ gasBudget f T ∈ Icc (c*e^2) (C*e^2)
  uniform : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioc 0 1 ∧ 2 ≤ |log d| ∧ PhysicalPower freeCloud T d ∧
    ∀ e ∈ Ioc 0 r, ∀ f, CloudWindow h T e A B f → PhysicalPower f T d ∧
      InformationBounds h f T e d ∧ InitialSamplingBounds h f e d ∧ SamplingBounds h f T e A d

theorem paperCloudExists (hp : GasProfile h) :
    ∃ T r A B c C, PaperCloud h T r A B c C := by
  obtain ⟨U,δ,A,B,c,C,hU,hδ,hA,hB,hc,hC,hw⟩ := cloudTwoSided hp
  obtain ⟨V,r,hV,hr,hu⟩ := uniformPower hp
  obtain ⟨W,hW,h0⟩ := uniformReference hp
  let T := min U (min V W)
  have ht : 0 < T := lt_min hU (lt_min hV.1 hW)
  have ht' : T ≤ U := min_le_left _ _
  have hv : T ≤ V := (min_le_right _ _).trans (min_le_left _ _)
  have hw' : T ≤ W := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨f,hf,_⟩ := hw T ⟨ht,ht'⟩ δ ⟨hδ,le_rfl⟩
  refine ⟨T,min δ (min r 1),A,B,T*c,T*C,hf.time,⟨lt_min hδ (lt_min hr one_pos),
    (min_le_right _ _).trans (min_le_right _ _)⟩,mul_pos ht hc,mul_pos ht hC,?_,?_⟩
  · intro e he
    obtain ⟨g,hg,_,_,hb⟩ := hw T ⟨ht,ht'⟩ e ⟨he.1,(le_min_iff.mp he.2).1⟩
    exact ⟨g,hg,hb⟩
  filter_upwards [smallDiameter,hu,h0] with d hd hp' hq
  have h1 : d ∈ Ioc 0 1 := ⟨hd.1.1,by linarith [hd.1.2]⟩
  refine ⟨h1,hd.2.1,hq T ⟨ht,hw'⟩ hf.time,?_⟩
  intro e he g hg
  have he' := le_min_iff.mp (le_min_iff.mp he.2).2
  have hm := hp' T ⟨ht,hv⟩ e ⟨he.1,he'.1⟩ A B g hg
  exact ⟨hm,hg.informationBounds hp h1 hd.2.1 hm,hg.initialSamplingBounds hp h1,
    hg.samplingBounds hp ⟨he.1,he'.2⟩ (hv.trans hV.2) hd.1 hm hd.2.1 hd.2.2⟩
end P23081
