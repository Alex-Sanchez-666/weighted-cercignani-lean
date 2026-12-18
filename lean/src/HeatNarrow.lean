import HeatVanishing
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {γ ν q H₀ : ℝ} {b : ℝ → ℝ}

lemma HeatAngular.rare_diss (h : HeatAngular d b ν) (hg : -(d:ℝ) < γ)
    (hq : γ+ν-2 < q) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ R : ℝ in atTop,
      diss (d:=d) (product γ b) (heatTest (rareShare R) R) <
        ENNReal.ofReal k * entropy (bracket q) (heatTest (d:=d) (rareShare R) R) := by
  obtain ⟨C,hC,hc⟩ := h.two_temperature hg
  obtain ⟨c,hc',he⟩ := heat_annulus h.dim (bracket_radial q).toProfile
  obtain ⟨D,hD,hd⟩ := (bracket_power q).2
  have hh := (heatRatio_small (γ:=γ) (ν:=ν) (q:=q) (by linarith)).const_mul (C*D)
  rw [mul_zero] at hh
  filter_upwards [rare_path.test,hd,eventually_ge_atTop (4*((d:ℝ)+6)),
    hh.eventually (gt_mem_nhds (mul_pos hk hc'))] with R hr ht hl hs
  have hp := hr.warm
  have ha := hr.mass.1
  apply lt_of_le_of_lt (hc hr.toTwoHeat)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (he hr hl) (zero_le _))
  rw [← ENNReal.ofReal_mul hk.le]
  have hw := (bracket_radial q).pos _ hr.radius
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  rw [heatRatio,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hs
  rw [power] at ht
  apply lt_of_mul_lt_mul_left _ hD.le
  unfold heatLog at hs
  linarith only [mul_lt_mul_of_pos_left hs ha,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ k*c*rareShare R*R^2)]
end P23081.V3

