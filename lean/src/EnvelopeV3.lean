import PowerCostV3
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace P23081.V3

def lowerTail (k : ℝ → ℝ) (R : ℝ) := sInf (k '' Ici R)
def tailScale (k : ℝ → ℝ) (R : ℝ) := 1/(1+lowerTail k R)
variable {k : ℝ → ℝ} (hk : ∀ᶠ r in atTop, 0 ≤ k r)
include hk
theorem lower_tail_bounds : ∀ᶠ R in atTop,
    0 ≤ lowerTail k R ∧ lowerTail k R ≤ k R ∧
    ∃ s ≥ R, k s ≤ lowerTail k R + 1 := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 hk
  filter_upwards [eventually_ge_atTop a] with R hR
  have hmem : k R ∈ k '' Ici R := mem_image_of_mem _ (show R ∈ Ici R from mem_Ici.mpr (le_refl R))
  have hnn : ∀ x ∈ k '' Ici R, 0 ≤ x := by
    rintro _ ⟨y,hy,rfl⟩
    exact ha y (le_trans hR hy)
  refine ⟨le_csInf ⟨_,hmem⟩ hnn,csInf_le ⟨0,hnn⟩ hmem,?_⟩
  obtain ⟨_,⟨s,hs,rfl⟩,hh⟩ := exists_lt_of_csInf_lt
    (show (k '' Ici R).Nonempty from ⟨_,hmem⟩) (show lowerTail k R < lowerTail k R + 1 by linarith)
  exact ⟨s,hs,hh.le⟩

theorem tail_diverges : Tendsto (lowerTail k) atTop atTop ↔ Tendsto k atTop atTop := by
  constructor
  · intro h
    exact tendsto_atTop_mono' _ ((lower_tail_bounds hk).mono fun _ h => h.2.1) h
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨a,ha⟩ := eventually_atTop.1 (h.eventually (eventually_ge_atTop b))
    filter_upwards [eventually_ge_atTop a] with R hR
    apply le_csInf ((nonempty_Ici).image _)
    rintro _ ⟨y,hy,rfl⟩
    exact ha y (le_trans hR hy)

theorem uniform_energy_iff {T : ℝ → ℝ} (ht : ∀ᶠ R in atTop, 0 ≤ T R)
    (hs : Comparable T (tailScale k)) :
    Tendsto T atTop (𝓝 0) ↔ Tendsto k atTop atTop := by
  rw [← tail_diverges hk]
  constructor
  · intro h
    obtain ⟨C,hC,hb⟩ := hs.2
    refine tendsto_atTop.2 fun a => ?_
    have hpos : 0 < (1+|a|)*C := by positivity
    filter_upwards [hb,lower_tail_bounds hk,h.eventually (gt_mem_nhds
      (show 0 < 1/((1+|a|)*C) by positivity))] with r hr hn he
    have hh : 1/(1+lowerTail k r) < 1/(1+|a|) := by
      apply lt_of_le_of_lt hr
      apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left he hC)
      field_simp
    have hp : 0 < 1+lowerTail k r := by linarith [hn.1]
    have hh' := (div_lt_div_iff₀ hp (by positivity : 0 < 1+|a|)).mp hh
    linarith [le_abs_self a]
  · intro h
    obtain ⟨C,_,hb⟩ := hs.1
    have ha : Tendsto (fun r => 1+lowerTail k r) atTop atTop :=
      tendsto_atTop_mono (show lowerTail k ≤ fun r => 1 + lowerTail k r from fun r => by dsimp; linarith) h
    have hz : Tendsto (fun r => C * tailScale k r) atTop (𝓝 0) := by
      simpa [tailScale] using (tendsto_const_nhds (x := C)).mul ha.inv_tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ht hb

theorem tail_approx_cost : ∀ᶠ R in atTop, ∃ s ≥ R,
    (1+k s) * tailScale k R ≤ 2 ∧ 0 < tailScale k R := by
  filter_upwards [lower_tail_bounds hk] with R h
  obtain ⟨s,hs,hu⟩ := h.2.2
  have hp : 0 < 1+lowerTail k R := by linarith [h.1]
  refine ⟨s,hs,?_,one_div_pos.mpr hp⟩
  unfold tailScale
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith [h.1]
end P23081.V3
