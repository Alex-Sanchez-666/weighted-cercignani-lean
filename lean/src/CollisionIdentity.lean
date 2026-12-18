import SymmetricTest
open MeasureTheory Real Set Filter
namespace P23081

theorem CollisionSymmetry.weak (hs : CollisionSymmetry) {g φ : R3 → ℝ}
    (hg : Measurable g) (hφ : Measurable φ) (hi : Integrable (weakTerm g φ) base) :
    (∫ z, hardWeight z * symTest (pairTest g φ) (pairMap z) ∂base) =
      4 * ∫ v, φ v * gasQ g g v := by
  have hm := pairTestMeas hg hφ
  have hj : Integrable (pairTest g φ) pairLaw := by
    rw [pairIntegrable hm]
    simp_rw [pullTest]
    exact hi
  have hk : Measurable (symTest (pairTest g φ)) :=
    (hm.add (hm.comp hs.time.measurable)).add ((hm.comp hs.labels.measurable).add
      (hm.comp (hs.time.measurable.comp hs.labels.measurable)))
  rw [← pairIntegral hk,hs.average hm hj,pairIntegral hm,weakIntegral hi]
  simp_rw [pullTest]

theorem symConstant (g : R3 → ℝ) (p : PairState) :
    symTest (pairTest g (fun _ => 1)) p = 0 := by
  simp only [symTest,pairTest,exchange,relabel,Prod.fst_swap,Prod.snd_swap]
  ring

theorem symEntropy {g : R3 → ℝ} (hp : ∀ x, 0 < g x) (p : PairState) :
    symTest (pairTest g (fun v => 1+log (g v))) p =
      -4*diss (g p.1.1*g p.1.2) (g p.2.1*g p.2.2) := by
  simp only [symTest,pairTest,exchange,relabel,Prod.fst_swap,Prod.snd_swap]
  rw [diss,log_div (mul_pos (hp _) (hp _)).ne' (mul_pos (hp _) (hp _)).ne',
    log_mul (hp _).ne' (hp _).ne',log_mul (hp _).ne' (hp _).ne']
  ring

variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
theorem CloudWindow.localMass (hw : CloudWindow h T e A B f) (hs : CollisionSymmetry)
    (ht : t ∈ Icc 0 T) (x : R3) : (∫ v, qSection f t (x,v)) = 0 := by
  have hg : Measurable (f t x) := (hw.mild.sectionMeas t).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  have hi := hw.weakInt ht x (φ := fun _ => 1) measurable_const zero_le_one
    (fun v => by simpa using weightOne t (x,v))
  have he := hs.weak hg measurable_const hi
  simp only [symConstant,mul_zero,integral_zero,one_mul] at he
  unfold qSection
  dsimp
  linarith

theorem CloudWindow.localEntropy (hw : CloudWindow h T e A B f) (hs : CollisionSymmetry)
    (ht : t ∈ Icc 0 T) (x : R3) :
    (∫ v, entropySource f t (x,v)) = -D hardSection (f t x) := by
  have hg : Measurable (f t x) := (hw.mild.sectionMeas t).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  have hp : ∀ v, 0 < f t x v := hw.mild.strictPos hw.time hw.small ht x
  have hm : Measurable (fun v => 1+log (f t x v)) := measurable_const.add hg.log
  have hi := hw.weakInt ht x hm (show 0 ≤ 1+gasLogConst by linarith [gasLogConstPos])
    (fun v => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one,add_mul,one_mul]
      exact add_le_add (weightOne _ _) (hw.logBound ht (x,v)))
  have he := hs.weak hg hm hi
  have hh (z) : hardWeight z * symTest (pairTest (f t x) (fun v => 1+log (f t x v))) (pairMap z) =
      -4*hardTerm f t x z := by
    rw [symEntropy hp]
    exact mul_left_comm _ _ _
  simp_rw [hh] at he
  rw [integral_const_mul,← hardFormula] at he
  change (∫ v, (1+log (f t x v))*gasQ (f t x) (f t x) v) = _
  linarith
end P23081
