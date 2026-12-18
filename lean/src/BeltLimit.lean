import Inlet
import ChordFee
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {B : Kernel} {F : Phase d → ℝ} {G : ℕ → Phase d → ℝ}

lemma chordFee_limit [NeZero d] (h : ∀ᵐ p, Tendsto (fun n => G n p) atTop (𝓝 (F p))) :
    ∀ᵐ v : Vel d, ∀ᵐ r ∂rays d, ∀ᵐ p ∂surfPair d,
      Tendsto (fun n => chordFee B (G n) (v,r,p)) atTop (𝓝 (chordFee B F (v,r,p))) := by
  filter_upwards [inlet_ae h] with v hv
  filter_upwards [hv] with r hr
  have h₁ := (Measure.quasiMeasurePreserving_fst (ν:=surf d)).ae hr
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ:=surf d)).ae hr
  filter_upwards [h₁,h₂] with p hp hq
  exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ((hq.sub hp).pow 2))
    (Or.inr ENNReal.ofReal_ne_top)


lemma dirForm_limit [NeZero d] (hb : Measurable (uncurry B)) (hf : Measurable F)
    (hg : ∀ n, Measurable (G n)) (h : ∀ᵐ p, Tendsto (fun n => G n p) atTop (𝓝 (F p))) :
    dirForm B F ≤ liminf (fun n => dirForm B (G n)) atTop := by
  rw [chordFee_int hb hf]
  simp_rw [fun n => chordFee_int hb (hg n)]
  have hm := chordFee_meas hb hf
  have hn (n) := chordFee_meas hb (hg n)
  let A := {z | chordFee B F z ≤ liminf (fun n => chordFee B (G n) z) atTop}
  have ha : MeasurableSet A := measurableSet_le hm (Measurable.liminf hn)
  refine le_trans ?_ (lintegral_liminf_le hn)
  apply lintegral_mono_ae
  refine (Measure.ae_prod_iff_ae_ae ha).mpr ?_
  filter_upwards [chordFee_limit (B:=B) h] with v hv
  have hx : MeasurableSet {y | (v,y) ∈ A} := ha.preimage (measurable_const.prodMk measurable_id)
  refine (Measure.ae_prod_iff_ae_ae hx).mpr ?_
  filter_upwards [hv] with r hr
  filter_upwards [hr] with p hp
  exact hp.liminf_eq.ge

theorem belt_limit (hd : 2 ≤ d) {γ ν : ℝ} {D : ℝ≥0∞} (hf : Measurable F)
    (hg : ∀ n, Measurable (G n)) (h : ∀ᵐ p, Tendsto (fun n => G n p) atTop (𝓝 (F p)))
    (hu : ∀ n, BeltBound γ ν (G n) D) : BeltBound γ ν F D := by
  haveI : NeZero d := ⟨by omega⟩
  intro S hs
  refine (dirForm_limit ((hs.family hd ν).coupled_meas γ) hf hg h).trans ?_
  exact liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => hu n S hs))

end P23081.V3

