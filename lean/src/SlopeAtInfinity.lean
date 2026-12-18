import CountFloor
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F G u v : ℝ → ℝ} {a c L : ℝ}

lemma eventual_above (hf : ∀ᶠ x in atTop, HasDerivAt F (u x) x)
    (hg : ∀ᶠ x in atTop, HasDerivAt G (v x) x)
    (hp : ∀ᶠ x in atTop, 0 < v x) (ht : Tendsto G atTop atTop)
    (ha : ∀ᶠ x in atTop, c < u x/v x) (he : a < c) :
    ∀ᶠ x in atTop, a < F x/G x := by
  let J := fun x => F x-c*G x
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hf.and (hg.and (hp.and ha)))
  have hj (x : ℝ) (hx : x ∈ Ici R) : HasDerivAt J (u x-c*v x) x ∧ 0 ≤ u x-c*v x := by
    obtain ⟨hf,hg,hp,ha⟩ := hR x hx
    exact ⟨hf.sub (hg.const_mul c),sub_nonneg.mpr ((lt_div_iff₀ hp).mp ha).le⟩

  have hm : MonotoneOn J (Ici R) := monotoneOn_of_deriv_nonneg (convex_Ici R)
    (fun x hx => (hj x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hj x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
    (fun x hx => by
      obtain ⟨hd,hh⟩ := hj x (interior_subset hx)
      rw [hd.deriv]; exact hh)
  have hh := ht.eventually (eventually_gt_atTop (-J R / (c-a)))
  filter_upwards [hh,ht.eventually (eventually_gt_atTop 0),eventually_ge_atTop R] with x hs hg hx
  have hi := (div_lt_iff₀ (sub_pos.mpr he)).mp hs
  have hl := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rw [lt_div_iff₀ hg]
  unfold J at hi hl
  linarith

theorem slope_ratio_limit (hf : ∀ᶠ x in atTop, HasDerivAt F (u x) x)
    (hg : ∀ᶠ x in atTop, HasDerivAt G (v x) x)
    (hp : ∀ᶠ x in atTop, 0 < v x) (ht : Tendsto G atTop atTop)
    (hl : Tendsto (fun x => u x/v x) atTop (𝓝 L)) :
    Tendsto (fun x => F x/G x) atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨c,hc,hc'⟩ := exists_between ha
    exact eventual_above hf hg hp ht (hl.eventually (lt_mem_nhds hc')) hc
  intro a ha
  obtain ⟨c,hc,hc'⟩ := exists_between ha
  have h : ∀ᶠ x in atTop, -c < -u x / v x := by
    filter_upwards [hl.eventually (gt_mem_nhds hc)] with x hx
    rw [neg_div,neg_lt_neg_iff]
    exact hx
  have hi := eventual_above (F:=fun x => -F x) (u:=fun x => -u x)
    (hf.mono fun x h => h.neg) hg hp ht h (neg_lt_neg hc')
  simpa only [neg_div,neg_lt_neg_iff] using hi

end P23081.V3

