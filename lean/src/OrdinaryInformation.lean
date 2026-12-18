import DrawGap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

variable {p u : GasTuple s → ℝ}

lemma DrawData.KL (a : DrawData f t δ θ p u)
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ |log δ|)
    (hsmall : drawMult*δ^(drawEx θ) ≤ 1/2) :
    IsProbabilityMeasure (pooledTuple u) ∧
    klDiv (pooledTuple u) (sample (profileLaw (gasSection f t)) s) ≤
      ENNReal.ofReal (drawKLRate*bridgeScale δ (drawEx θ)) := by
  let b := (tupleDensity f t : GasTuple s → ℝ)
  let m := ∫ z, u z
  have hb : ∀ x, 0 < b x := hw.tuplePositive ht
  have hi := hw.tupleInt ht s
  have hm := tupleMass (hw.unitMass hp ht) s
  have hl : 1/2 ≤ m := by
    have hz := densityMassError a.int hi hm ((a.L1 hw ht hd hs hu).trans hsmall)
    unfold m
    linarith [(abs_le.mp hz).1]
  have hpos : 0 < m := by linarith
  have hn : ∀ x, 0 ≤ u x/m := fun x => div_nonneg (a.nonneg x) hpos.le
  haveI : IsProbabilityMeasure (densityLaw volume b) :=
    densityProbability (fun x => (hb x).le) hi hm
  haveI hP : IsProbabilityMeasure (pooledTuple u) :=
    densityProbability hn (a.int.div_const m) (by rw [integral_div]; exact div_self hpos.ne')
  obtain ⟨hj,hk⟩ := a.gap hw hp ht hd hq hs hu
  obtain ⟨hg,he⟩ := normalizedLogIntegral a.nonneg hb a.int hi hpos rfl hm hj
  obtain ⟨hac,hit,htot⟩ := densityInformation hn hb (a.meas.div_const m) (hw.tupleMeas s t) hg
  rw [hw.tupleLaw ht s]
  refine ⟨hP,(infoKL (P := pooledTuple u) hac hit).trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  refine (htot.trans_le he).trans ?_
  have hx : 0 ≤ ∫ x, entropyGap (u x) (b x) :=
    integral_nonneg fun x => gapNonneg (a.nonneg x) (hb x)
  exact (div_le_div_of_nonneg_left hx (by norm_num : (0:ℝ)<1/2) hl).trans (by unfold b; linarith)

theorem ordinary_information (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hT : T ≤ treeWindow)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ |log δ|)
    (hsmall : drawMult*δ^(drawEx θ) ≤ 1/2)
    (ha : (∫ x : GasTuple s, |physicalSeries f δ t x-tupleDensity f t x|) ≤ δ^θ) :
    let U := ordinaryLaw ((initialEnsemble h e δ).map (fun z => evolve δ z t)) s
    IsProbabilityMeasure U ∧ klDiv U (sample (profileLaw (gasSection f t)) s) ≤
      ENNReal.ofReal (drawKLRate*bridgeScale δ (drawEx θ)) := by
  obtain ⟨u,he,ha'⟩ := draw_exists hw hp ht hd hs hT ha
  dsimp only
  rw [he]
  exact ha'.KL hw hp ht hd hq hs hu hsmall

end P23081.V3

