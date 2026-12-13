import GasDuhamel
open MeasureTheory Real Set Filter
namespace P23081
abbrev GasPoint := ℝ × GasState
def GasMeas (g : GasField) := Measurable (fun z : GasPoint => g z.1 z.2.1 z.2.2)
variable {X : Type*} [MeasurableSpace X] {g l : GasField}

theorem GasMeas.eval (hg : GasMeas g) {s : X → ℝ} {x v : X → R3}
    (hs : Measurable s) (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun y => g (s y) (x y) (v y)) :=
  Measurable.comp hg (hs.prodMk (hx.prodMk hv))

theorem jumpEval (v w : R3) (a : ℝ × ℝ) : gasJump v w a = jump ((v,w),a) := by unfold gasJump jump; rfl

theorem jumpJoint {v w : X → R3} {a : X → ℝ × ℝ}
    (hv : Measurable v) (hw : Measurable w) (ha : Measurable a) :
    Measurable (fun y => gasJump (v y) (w y) (a y)) :=
  by
    simp_rw [jumpEval]
    exact jump_meas.comp ((hv.prodMk hw).prodMk ha)

theorem termJoint (hg : GasMeas g) (hl : GasMeas l) {s : X → ℝ} {x v w : X → R3}
    {a : X → ℝ × ℝ} (hs : Measurable s) (hx : Measurable x) (hv : Measurable v)
    (hw : Measurable w) (ha : Measurable a) :
    Measurable (fun y => gasTerm (g (s y) (x y)) (l (s y) (x y)) (v y) (w y) (a y)) := by
  have hj := jumpJoint hv hw ha
  exact ((hv.sub hw).norm.mul (ha.fst.sin.div_const _)).mul
    (((hg.eval hs hx (hv.add hj)).mul (hl.eval hs hx (hw.sub hj))).sub
      ((hg.eval hs hx hv).mul (hl.eval hs hx hw)))

theorem paramIntegral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {f : X → Y → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ y, f x y ∂μ) :=
  hf.stronglyMeasurable.integral_prod_right.measurable

theorem angularJoint (hg : GasMeas g) (hl : GasMeas l) {s : X → ℝ} {x v w : X → R3}
    (hs : Measurable s) (hx : Measurable x) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun y => ∫ a, gasTerm (g (s y) (x y)) (l (s y) (x y)) (v y) (w y) a ∂angles) := by
  apply paramIntegral
  exact termJoint hg hl (hs.comp measurable_fst) (hx.comp measurable_fst)
    (hv.comp measurable_fst) (hw.comp measurable_fst) measurable_snd

theorem gasQJoint (hg : GasMeas g) (hl : GasMeas l) {s : X → ℝ} {x v : X → R3}
    (hs : Measurable s) (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun y => gasQ (g (s y) (x y)) (l (s y) (x y)) (v y)) := by
  unfold gasQ
  apply paramIntegral
  exact angularJoint hg hl (hs.comp measurable_fst) (hx.comp measurable_fst)
    (hv.comp measurable_fst) measurable_snd

theorem duhamelMeas (hg : GasMeas g) (hl : GasMeas l) : GasMeas (duhamel g l) := by
  unfold GasMeas duhamel
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply paramIntegral
  let S := {p : GasPoint × ℝ | p.2 ∈ Ioc 0 p.1.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have hx : Measurable (fun p : GasPoint × ℝ => back p.1.1 p.2 p.1.2.1 p.1.2.2) := by
    unfold back; fun_prop
  exact (gasQJoint hg hl measurable_snd hx measurable_fst.snd.snd).indicator hS
end P23081
