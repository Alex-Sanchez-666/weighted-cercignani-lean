import HardSphereBalance
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def virialSource (f : GasField) (t : ℝ) (z : GasState) :=
  gasWeight t z * qSection f t z

theorem symWeight (g : R3 → ℝ) (t : ℝ) (x : R3) (z : Phase) :
    symTest (pairTest g (fun v => gasWeight t (x,v))) (pairMap z) = 0 := by
  have he := cloudElastic t x z.1.1 z.1.2 (jump z) (elastic_energy _ _ _ _)
  simp only [symTest,pairTest,exchange,relabel,Prod.fst_swap,Prod.snd_swap,pairMap,gasWeight]
  linear_combination (g z.1.1*g z.1.2 - g (z.1.1+jump z)*g (z.1.2-jump z)) * he

variable {h : R3 → ℝ} {T e A B t s : ℝ} {f : GasField}
theorem CloudWindow.localWeight (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3) :
    (∫ v, virialSource f t (x,v)) = 0 := by
  have hg : Measurable (f t x) := (hw.mild.sectionMeas t).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun v => gasWeight t (x,v)) :=
    (weightMeas t).comp (measurable_const.prodMk measurable_id)
  have hi := hw.weakInt ht x hm zero_le_one (fun v => by
    rw [abs_of_nonneg (zero_le_one.trans (weightOne _ _)),one_mul])
  have he := hardSphereSymmetry.weak hg hm hi
  simp only [symWeight,mul_zero,integral_zero] at he
  change (∫ v, gasWeight t (x,v)*gasQ (f t x) (f t x) v) = 0
  linarith

theorem weightTravel (t s : ℝ) (z : GasState) :
    gasWeight s (travel t s z) = gasWeight t z := by
  simp only [gasWeight,travel,(cloudTravel t s z.1 z.2).1]

theorem CloudWindow.weightPathBound (hw : CloudWindow h T e A B f) (hs : s ∈ Icc 0 T)
    (t : ℝ) (z : GasState) :
    |virialSource f s (travel t s z)| ≤ (16*exp (1/16)*pathRate)*gasMajor t z := by
  have hv := speed_one z.2
  have he : speed z.2 ≤ speed z.2 ^ 2 := by nlinarith
  have hn := hw.mild.control
  have hh := gasQBound hn.pos hn.pos hn.bound hn.bound hw.time.small hs (back t s z.1 z.2) z.2
  have hx := zero_le_one.trans (weightOne s (travel t s z))
  rw [virialSource,abs_mul,abs_of_nonneg hx]
  refine (mul_le_mul_of_nonneg_left hh hx).trans ?_
  have ha := pathEnvelope (hs.2.trans hw.time.small) (t := t) z
  have hb := mul_le_mul he ha (mul_nonneg hx (exp_pos _).le) (sq_nonneg _)
  have hc := mul_le_mul_of_nonneg_left hb pathRateNonneg
  unfold gasMajor pathRate at *
  exact le_trans (le_of_eq (by ring)) (hc.trans_eq (by ring))

theorem CloudWindow.virialMeas (hw : CloudWindow h T e A B f) :
    Measurable (fun p : ℝ × GasState => virialSource f p.1 p.2) := by
  have hm : Measurable (fun p : ℝ × GasState => gasWeight p.1 p.2) := by
    unfold gasWeight cloudY; fun_prop
  exact hm.mul hw.qMeas
end P23081
