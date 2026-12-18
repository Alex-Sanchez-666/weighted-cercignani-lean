import DiffusionBelt
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def beyond (d : ℕ) (s : ℝ) := {p : Phase d | s < radius p}
def trim (s : ℝ) (F : Phase d → ℝ) := (beyond d s).indicator F
def trimmedCost (s γ : ℝ) (H : LandField d) :=
  ∫⁻ p in beyond d s, kinetic γ (radius p) * fieldCost H p

lemma beyond_meas (d : ℕ) (s : ℝ) : MeasurableSet (beyond d s) :=
  measurableSet_lt measurable_const radius_cont.measurable

lemma trim_meas {F : Phase d → ℝ} (hf : Measurable F) (s : ℝ) :
    Measurable (trim s F) := hf.indicator (beyond_meas d s)

lemma trim_state (F : Phase d → ℝ) (s : ℝ) (v : Vel d) (r : Radius) :
    trim s F ∘ state v r.val = if s < r.val then F ∘ state v r.val else 0 := by
  funext k
  by_cases h : s < r.val <;> simp [trim,beyond,h]

lemma trimmed_polar [NeZero d] {F : Phase d → ℝ} (hf : ContDiff ℝ 1 F)
    (s γ : ℝ) : trimmedCost s γ (classicalField F) =
      ∫⁻ v, ∫⁻ r : Radius, (if s < r.val then kinetic γ r.val * circleCost F v r.val else 0) ∂rays d := by
  have hk : Measurable (kinetic γ) := by unfold kinetic; fun_prop
  have hm := ((hk.comp radius_cont.measurable).mul (classical_meas hf)).indicator (beyond_meas d s)
  rw [trimmedCost,← lintegral_indicator (beyond_meas d s)]
  refine (phase_lintegral hm).trans ?_
  apply lintegral_congr; intro v
  apply lintegral_congr; intro r
  by_cases hr : s < r.val
  · simp only [indicator, beyond,mem_setOf_eq,radius_state,hr,if_true,comp_apply,circleCost]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · simp [indicator,beyond,hr]

theorem smooth_belts (hd : 2 ≤ d) {F : Phase d → ℝ} (hf : ContDiff ℝ 1 F)
    (s γ : ℝ) : BeltBound γ 2 (trim s F) (area d * 4 * trimmedCost s γ (classicalField F)) := by
  haveI : NeZero d := ⟨by omega⟩
  intro S hs
  have he : area d * 4 ≠ ⊤ := ENNReal.mul_ne_top (area_fin _) (by finiteness)
  rw [dirForm_polar ((hs.family hd 2).coupled_meas γ) (trim_meas hf.continuous.measurable _),
    trimmed_polar hf,← lintegral_const_mul' _ _ he]
  apply lintegral_mono; intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ he]
  apply lintegral_mono; intro r
  dsimp only
  rw [trim_state]
  by_cases hr : s < r.val
  swap
  · simp [hr,form,edge,inc]
  have ht := hs.small r.val r.property
  rw [if_pos hr,if_pos hr]
  change form (rate (product γ (belt d 2 (S r.val))) r.val) (F ∘ state v r.val) ≤ _
  rw [belt_form_eq 2 γ r.property ht
    (hf.continuous.measurable.comp (state_cont_right v r.val).measurable),mul_left_comm (area d * 4)]
  exact mul_le_mul_of_nonneg_left (diff_belt_form hd hf v r.val ht) (zero_le _)

end P23081.V3

