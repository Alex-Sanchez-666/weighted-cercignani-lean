import CollidePolar
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem outgoing_ae [NeZero d] {P : Phase d → Prop} (h : ∀ᵐ p, P p) :
    ∀ᵐ v, ∀ᵐ w, ∀ᵐ σ ∂surf d, P (after (v,w) σ) := by
  obtain ⟨s,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let G := s.indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable G := measurable_const.indicator hm
  have hj : ∀ᵐ p ∂volume, G p = 0 := by
    filter_upwards [(show ∀ᵐ p ∂volume, p ∉ s from by simpa [ae_iff] using hz)] with p hp
    exact indicator_of_notMem hp _
  have hc := collision_reversal (B:=fun _ _ => 1) measurable_const
    (F:=fun z : Phase d × Phase d => G z.1) (hg.comp measurable_fst)
  simp only [collisions,Prod.fst_swap,ENNReal.ofReal_one,one_mul] at hc
  have he : (∫⁻ v, ∫⁻ w, ∫⁻ σ, G (after (v,w) σ) ∂surf d) = 0 := by
    rw [hc]
    have hi := (hg.comp (measurable_fst (β := Dir d))).lintegral_prod_right' (ν:=surf d)
    change (∫⁻ v, ∫⁻ w, ∫⁻ _ : Dir d, G (v,w) ∂surf d) = 0
    refine (lintegral_prod (μ:=volume) (ν:=volume) _ hi.aemeasurable).symm.trans ?_
    apply (lintegral_eq_zero_iff hi).mpr
    filter_upwards [hj] with p hp
    simp [hp,Function.comp]
  have hu := hg.comp after_cont.measurable
  have hk := hu.lintegral_prod_right' (ν:=surf d)
  have hw := hk.lintegral_prod_right' (ν:=volume)
  filter_upwards [(lintegral_eq_zero_iff hw).mp he] with v hv
  filter_upwards [(lintegral_eq_zero_iff (hk.comp (measurable_const.prodMk measurable_id))).mp hv]
    with w hw'
  filter_upwards [(lintegral_eq_zero_iff (hu.comp (measurable_const.prodMk measurable_id))).mp hw']
    with σ hσ
  by_contra hn
  have hx : after (v,w) σ ∈ s := hs hn
  change G (after (v,w) σ) = 0 at hσ
  unfold G at hσ
  rw [indicator_of_mem hx] at hσ
  exact one_ne_zero hσ

end P23081.V3

