import LandauTrim
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev ChordSpace (d : ℕ) := Vel d × Radius × Pair d
abbrev chords (d : ℕ) := (volume : Measure (Vel d)).prod ((rays d).prod (surfPair d))

def chordFee (B : Kernel) (F : Phase d → ℝ) (z : ChordSpace d) :=
  rate B z.2.1.val (arc z.2.2) * inc (F ∘ state z.1 z.2.1.val) z.2.2

variable {B : Kernel} {F : Phase d → ℝ}

lemma chordFee_meas (hb : Measurable (uncurry B)) (hf : Measurable F) :
    Measurable (chordFee B F) := by
  refine Measurable.mul ?_ ?_
  · exact (hb.comp (f:=fun z : ChordSpace d => (z.2.1.val,arc z.2.2))
      ((measurable_subtype_coe.comp measurable_snd.fst).prodMk
        (arc_cont.measurable.comp measurable_snd.snd))).ennreal_ofReal
  · unfold inc state
    fun_prop

lemma chordFee_int [NeZero d] (hb : Measurable (uncurry B)) (hf : Measurable F) :
    dirForm B F = ∫⁻ z, chordFee B F z ∂chords d := by
  have hm := chordFee_meas hb hf
  rw [dirForm,collisions_polar hb (deltaSq_meas hf),lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr; intro v
  exact (lintegral_prod _ (hm.comp (f:=fun r => (v,r))
    (measurable_const.prodMk measurable_id)).aemeasurable).symm

end P23081.V3

