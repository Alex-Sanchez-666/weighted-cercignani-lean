import GasIntegral
open MeasureTheory Real Set Filter
namespace P23081

theorem integrateSplit {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g u v : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ∀ᵐ x ∂μ, f x - g x = u x + v x) :
    (∫ x, f x ∂μ) - (∫ x, g x ∂μ) = (∫ x, u x ∂μ) + (∫ x, v x ∂μ) := by
  rw [← integral_sub hf hg, ← integral_add hu hv]
  exact integral_congr_ae h

variable {T A D t : ℝ} {g l : GasField}
variable (hg : GasControl g T A) (hl : GasControl l T A) (hd : GasControl (g-l) T D)
  (hT : T ≤ 1/16) (ht : t ∈ Icc 0 T) (x v : R3)
include hg hl hd hT

theorem gasQSplit (ht : t ∈ Icc 0 T) (x v : R3) :
    gasQ (g t x) (g t x) v - gasQ (l t x) (l t x) v =
    gasQ ((g-l) t x) (g t x) v + gasQ (l t x) ((g-l) t x) v := by
  unfold gasQ
  refine integrateSplit (partnerInt hg hg hT ht x v) (partnerInt hl hl hT ht x v)
    (partnerInt hd hg hT ht x v) (partnerInt hl hd hT ht x v) ?_
  filter_upwards with w
  refine integrateSplit (gasAngleInt hg hg hT ht x v w) (gasAngleInt hl hl hT ht x v w)
    (gasAngleInt hd hg hT ht x v w) (gasAngleInt hl hd hT ht x v w) ?_
  filter_upwards with a
  simp only [gasTerm,Pi.sub_apply]
  ring

theorem duhamelSplit (ht : t ∈ Icc 0 T) (x v : R3) :
    duhamel g g t x v - duhamel l l t x v =
    duhamel (g-l) g t x v + duhamel l (g-l) t x v := by
  unfold duhamel
  refine integrateSplit (alongInt hg hg hT ht x v) (alongInt hl hl hT ht x v)
    (alongInt hd hg hT ht x v) (alongInt hl hd hT ht x v) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact gasQSplit hg hl hd hT ⟨hs.1.le,hs.2.trans ht.2⟩ (back t s x v) v

theorem duhamelDiff : GasBound (duhamel g g - duhamel l l) T (2*gasRate T*A*D) := by
  intro t ht x v
  simp only [Pi.sub_apply]
  rw [duhamelSplit hg hl hd hT ht x v]
  refine (abs_add_le _ _).trans ((add_le_add
    (duhamelBound hd.pos hg.pos hd.bound hg.bound hT t ht x v)
    (duhamelBound hl.pos hd.pos hl.bound hd.bound hT t ht x v)).trans_eq ?_)
  ring
end P23081
