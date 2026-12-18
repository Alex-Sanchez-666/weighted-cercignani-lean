import OrdinaryCorollary
import ReviewUniform
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {h : R3 → ℝ}

/-- Retain T ≤ treeWindow explicitly when locating the common cloud. -/
theorem sampling_window (hp : GasProfile h) :
    ∃ T r A B c C, T ≤ treeWindow ∧ PaperCloud h T r A B c C := by
  obtain ⟨U,δ,A,B,c,C,hU,hδ,_,_,hc,hC,hw⟩ := cloudTwoSided hp
  obtain ⟨V,r,hV,hr,hu⟩ := uniformPower hp
  obtain ⟨W,hW,h0⟩ := uniformReference hp
  let T := min U (min V W)
  have ht : 0 < T := lt_min hU (lt_min hV.1 hW)
  have ht' : T ≤ U := min_le_left _ _
  have hv : T ≤ V := (min_le_right _ _).trans (min_le_left _ _)
  have hw' : T ≤ W := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨_,hf,_⟩ := hw T ⟨ht,ht'⟩ δ ⟨hδ,le_rfl⟩
  refine ⟨T,min δ (min r 1),A,B,T*c,T*C,hv.trans hV.2,hf.time,
    ⟨lt_min hδ (lt_min hr one_pos),(min_le_right _ _).trans (min_le_right _ _)⟩,
    mul_pos ht hc,mul_pos ht hC,?_,?_⟩
  · intro e he
    obtain ⟨g,hg,_,_,hb⟩ := hw T ⟨ht,ht'⟩ e ⟨he.1,(le_min_iff.mp he.2).1⟩
    exact ⟨g,hg,hb⟩
  filter_upwards [smallDiameter,hu,h0] with δ hd hp' hq
  have h1 : δ ∈ Ioc 0 1 := ⟨hd.1.1,by linarith [hd.1.2]⟩
  refine ⟨h1,hd.2.1,hq T ⟨ht,hw'⟩ hf.time,?_⟩
  intro e he g hg
  have he' := le_min_iff.mp (le_min_iff.mp he.2).2
  have hm := hp' T ⟨ht,hv⟩ e ⟨he.1,he'.1⟩ A B g hg
  exact ⟨hm,hg.informationBounds hp h1 hd.2.1 hm,hg.initialSamplingBounds hp h1,
    hg.samplingBounds hp ⟨he.1,he'.2⟩ (hv.trans hV.2) hd.1 hm hd.2.1 hd.2.2⟩

open InformationTheory

def OrdinaryBounds (h : R3 → ℝ) (f : GasField) (e δ t : ℝ) (s : ℕ) : Prop :=
    let U := ordinaryLaw ((initialEnsemble h e δ).map (fun z => evolve δ z t)) s
    let V := sample (profileLaw (normalizedOne (firstSeries f δ t))) s
    let B₀ := sample (profileLaw (gasSection f t)) s
    IsProbabilityMeasure U ∧ IsProbabilityMeasure V ∧
    eventTV U V ≤ ordinaryRate 1*(δ^(diameterPower/2)+s*δ^diameterPower) ∧
    sampleInf U ≤ klDiv U B₀ ∧
    klDiv U B₀ ≤ ENNReal.ofReal (drawKLRate*bridgeScale δ (drawEx diameterPower)) ∧
    LabelOptimizer U

theorem uniform_ordinary {T r A B c C : ℝ} (hT : T ≤ treeWindow)
    (p : PaperCloud h T r A B c C) (hp : GasProfile h) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e ∈ Ioc 0 r, ∀ f : GasField, CloudWindow h T e A B f →
      ∀ t ∈ Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ |log δ| → OrdinaryBounds h f e δ t s := by
  filter_upwards [p.uniform,smallDiameter,ordinary_small] with δ hd hs hh
  intro e he f hw t ht n hn hl
  exact ordinary hw hp ht hT hd.1 (by linarith [hs.1.2]) hn hl
    (hd.2.2.2 e he f hw).1 hs.2.2 hh

end P23081.V3

