import FoldMoment
import Latitude
import PairSymmetry
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma angle_antipodal (u σ : R3) : angle u (-σ) = π-angle u σ := by
  rw [angle,inner_neg_right,neg_div,arccos_neg,angle]

theorem almost_interior {u : R3} (hu : u ≠ 0) :
    ∀ᵐ σ ∂surface, angle u σ ∈ Ioo 0 π ∧ angle u σ ≠ π/2 := by
  filter_upwards [latitudeNull hu ‖u‖,latitudeNull hu (-‖u‖),equatorNull hu,
    surfaceUnit] with σ hh hl he hs
  have hn := norm_pos_iff.mpr hu
  have hm := abs_real_inner_le_norm u σ
  rw [hs,mul_one] at hm
  have hi : cos (angle u σ) = inner ℝ u σ / ‖u‖ := by
    rw [angle]
    exact cos_arccos ((le_div_iff₀ hn).mpr (by linarith [(abs_le.mp hm).1]))
      ((div_le_iff₀ hn).mpr (by linarith [(abs_le.mp hm).2]))
  have hp : cos (angle u σ) * ‖u‖ = inner ℝ u σ := by rw [hi,div_mul_cancel₀ _ hn.ne']
  refine ⟨⟨lt_of_le_of_ne (arccos_nonneg _) ?_,lt_of_le_of_ne (arccos_le_pi _) ?_⟩,?_⟩
  · intro h; rw [← h,cos_zero,one_mul] at hp; exact hh hp.symm
  · intro h; rw [h,cos_pi,neg_one_mul] at hp; exact hl hp.symm
  · intro h; rw [h,cos_pi_div_two,zero_mul] at hp; exact he hp.symm

lemma surface_symmetrize {F G : R3 → ℝ≥0∞} (hf : Measurable F) (hg : Measurable G)
    (hh : ∀ᵐ σ ∂surface, F σ + F (-σ) = G σ + G (-σ)) :
    (∫⁻ σ, F σ ∂surface) = ∫⁻ σ, G σ ∂surface := by
  have he := lintegral_congr_ae hh
  rw [lintegral_add_left hf,lintegral_add_left hg,surfaceNeg hf,surfaceNeg hg,
    ← two_mul,← two_mul] at he
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp he

end P23081.V3

