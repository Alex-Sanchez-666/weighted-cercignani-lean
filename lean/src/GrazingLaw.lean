import PolarStrip
import AnnularUniform
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def grazingLaw (d : ℕ) (ν δ : ℝ) :=
  strip d (Ioo 0 δ) (fun x => ((2-ν)*δ^(ν-2))*x^(-1-ν))
def belt (d : ℕ) (ν t : ℝ) :=
  strip d (Ioo t (2*t)) (fun _ => t^(-1-ν))
def SmallAngle (t : ℝ) := t ∈ Ioc (0:ℝ) (1/4)

variable {t ν δ : ℝ}

lemma SmallAngle.front (h : SmallAngle t) : Ioo t (2*t) ⊆ V3.front :=
  fun x hx => interval_front (by linarith [h.2] : 2*t ≤ 1)
    ⟨h.1.trans hx.1,hx.2.le⟩

lemma grazing_front (hd : δ ∈ Ioc 0 1) : Ioo 0 δ ⊆ front :=
  fun _ hx => interval_front hd.2 ⟨hx.1,hx.2.le⟩

lemma grazing_meas (d : ℕ) (ν δ : ℝ) : Measurable (grazingLaw d ν δ) :=
  strip_meas _ measurableSet_Ioo (measurable_const.mul (measurable_id.pow_const _))

lemma belt_meas (d : ℕ) (ν t : ℝ) : Measurable (belt d ν t) :=
  strip_meas _ measurableSet_Ioo measurable_const

lemma grazing_polar (d : ℕ) (ν : ℝ) (hd : δ ∈ Ioc 0 1) (x : ℝ) :
    polarWeight d (grazingLaw d ν δ) x =
      (Ioo 0 δ).indicator (fun y => ((2-ν)*δ^(ν-2))*y^(-1-ν)) x :=
  strip_polar d (grazing_front hd) _ x

lemma belt_polar (d : ℕ) (ν : ℝ) (ht : SmallAngle t) (x : ℝ) :
    polarWeight d (belt d ν t) x = (Ioo t (2*t)).indicator (fun _ => t^(-1-ν)) x :=
  strip_polar d ht.front _ x

end P23081.V3

