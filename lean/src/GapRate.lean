import PairCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a : ℝ → ℝ≥0∞} {B : Kernel} {b : ℝ → ℝ} {g : ℝ → ℝ≥0∞}

def Dominates (B : Kernel) (g a : ℝ → ℝ≥0∞) :=
  ∀ r : ℝ, 0 < r → ∀ θ, g r * a θ ≤ rate B r θ

theorem product_dominates (γ : ℝ) (b : ℝ → ℝ) :
    Dominates (product γ b) (fun r => ENNReal.ofReal (r^γ)) (foldB b) := by
  intro r hr θ
  by_cases ht : θ ∈ front
  · dsimp only [foldB,rate,product]
    rw [indicator_of_mem ht,if_pos ht.2,ENNReal.ofReal_mul (by positivity)]
  · simp [foldB,ht]

theorem Dominates.form (h : Dominates B g a) (ha : Measurable a)
    (r : Radius) {Z : Dir d → ℝ} (hZ : Measurable Z) :
    g r.val * V3.form a Z ≤ V3.form (rate B r.val) Z := by
  rw [V3.form,← lintegral_const_mul _ (edge_meas ha hZ)]
  apply lintegral_mono; intro k
  dsimp only [edge]
  rw [← lintegral_const_mul _ (show Measurable (fun σ => a (arc (k,σ)) * inc Z (k,σ)) from ((ha.comp (arc_left k).measurable).mul
    ((inc_meas hZ).comp (measurable_const.prodMk measurable_id))))]
  apply lintegral_mono; intro σ
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h r.val r.property _) (zero_le _)

def spinCost (g : ℝ → ℝ≥0∞) (F : Phase d → ℝ) (Q : Iso d) :=
  ∫⁻ p, g (radius p) * deltaSq F (p,collide Q p)

theorem spin_polar [NeZero d] (hg : Measurable g) {F : Phase d → ℝ}
    (hF : Measurable F) (Q : Iso d) :
    spinCost g F Q =
      ∫⁻ v, ∫⁻ r, g r.val * ∫⁻ k, inc (F ∘ state v r.val) (k,turn Q k) ∂surf d ∂rays d := by
  unfold spinCost
  rw [phase_lintegral (by fun_prop)]
  refine lintegral_congr fun v => lintegral_congr fun r => ?_
  simp only [radius_state,collide_state]
  rw [← lintegral_const_mul _ (by fun_prop)]
  rfl

theorem spin_estimate [NeZero d] (hB : Measurable (uncurry B)) (hg : Measurable g)
    (ha : Measurable a) (h : Dominates B g a) (hu : uniformGap d a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Phase d → ℝ, Measurable F → ∀ Q : Iso d,
      spinCost g F Q ≤ C * dirForm B F := by
  obtain ⟨C,hC,hc⟩ := hu
  refine ⟨C,hC,?_⟩
  intro F hF Q
  rw [spin_polar hg hF,dirForm_polar hB hF,← lintegral_const_mul' _ _ hC]
  apply lintegral_mono; intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ hC]
  apply lintegral_mono; intro r
  have hm := hF.comp (state_cont_right v r.val).measurable
  apply le_trans (mul_le_mul_of_nonneg_left
    (hc _ hm _ (turn_preserves Q)) (zero_le _))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.form ha r hm) (zero_le _)

theorem Angular.spin_control (h : Angular d b) (γ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Phase d → ℝ, Measurable F → ∀ Q : Iso d,
      spinCost (fun r => ENNReal.ofReal (r^γ)) F Q ≤ C * dirForm (product γ b) F := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  exact spin_estimate (product_meas h.meas γ) (by fun_prop) (foldB_meas h.meas)
    (product_dominates γ b) h.uniform_gap

end P23081.V3

