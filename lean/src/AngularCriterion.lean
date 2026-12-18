import OrdinaryCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P W p : ℝ → ℝ} {γ H₀ : ℝ} {b : Kernel}

def positiveRatio (P : ℝ → ℝ) :=
  0 < liminf (fun R : ℝ => ENNReal.ofReal (P R / R^2)) atTop

theorem ratio_iff : positiveRatio P ↔ Below (power 2) P := by
  constructor
  · intro h
    obtain ⟨c,_,hc,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have hp := ENNReal.ofReal_pos.mp hc
    refine ⟨c⁻¹,inv_pos.mpr hp,?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hi,eventually_gt_atTop (0:ℝ)] with R hr ht
    have hj := (lt_div_iff₀ (sq_pos_of_pos ht)).mp ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (hc.trans hr))).mp hr)
    rw [power,Real.rpow_two,le_inv_mul_iff₀ hp]
    exact hj.le
  rintro ⟨c,hc,h⟩
  apply lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc))
  refine le_liminf_of_le (h:=?_)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with R hr ht
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (sq_pos_of_pos ht),inv_mul_le_iff₀ hc]
  simpa [power] using hr

theorem single_scale (hw : Radial W) (hp : Profile P) : Below W (quotientCost P) ↔
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → W R ≤ C*(P R/R^2) := by
  constructor
  · intro h
    obtain ⟨C,hc,h⟩ := hw.global hp h
    refine ⟨C,hc,?_⟩
    intro R hr
    simpa only [max_eq_right hr,quotientCost] using h R (zero_le_one.trans hr)
  rintro ⟨C,hc,h⟩
  exact ⟨C,hc,(eventually_ge_atTop (1:ℝ)).mono h⟩

theorem Angular.exact (ha : Angular d p) (hg : -(d:ℝ) < γ)
    (hw : Radial W) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (product γ p) W ↔
    positiveRatio (K (beta d p) γ) ∧ Below W (quotientCost (K (beta d p) γ)) := by
  rw [ha.exact_iff hg hw h₀,ratio_iff]

theorem AngularFloor.ordinary (ha : AngularFloor d b)
    (hg : -(d:ℝ) < γ) (hA : Profile (rawA d b γ)) (hK : Profile (rawK d b γ))
    (hw : Radial W) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (coupled γ b) W ↔
    positiveRatio (rawK d b γ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → W R ≤ C*(rawK d b γ R/R^2) := by
  rw [ha.ordinary_iff hg hA hK hw h₀,ratio_iff,single_scale hw hK]

end P23081.V3

