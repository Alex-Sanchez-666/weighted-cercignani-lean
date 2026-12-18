import ActiveJump
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f g : Vel d → ℝ} {P : ℝ → ℝ} {R H₀ : ℝ} {C : ℝ≥0∞}

def fund (P : ℝ → ℝ) (R : ℝ) (f g : Vel d → ℝ) :=
  ∫⁻ v, wt P ‖v‖ * hotSlice f R g v

lemma Profile.close_real (h : Profile P) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ⊤ ∧ ∀ x y, 1 ≤ x → 1 ≤ y → x ≤ 4*y → y ≤ 4*x →
      wt P x ≤ C * ENNReal.ofReal (P y) := by
  obtain ⟨C,hc,hc',h'⟩ := h.close
  refine ⟨C,hc,hc',?_⟩
  intro x y hx hy h₁ h₂
  have hh := h' ⊤ _ _ hx hy h₁ h₂
  rw [cap_top,show wt P y = ENNReal.ofReal (P y) by rw [wt,max_eq_right hy]] at hh
  exact hh

theorem Gas.fund_lower (hf : Gas H₀ f) (hg : Measurable g)
    (hD : 8*bath d ≤ R) (hP : Profile P) (hc : C ≠ ⊤)
    (hu : ∀ x y, 1 ≤ x → 1 ≤ y → x ≤ 4*y → y ≤ 4*x → wt P x ≤ C * ENNReal.ofReal (P y)) :
    fund P R f g ≤ 2*C * invoice P (burnt f R g) := by
  have hu' := mul_le_mul_of_nonneg_left hf.retained_mass (zero_le (fund P R f g))
  rw [mul_one,mul_left_comm,fund,← outer_int (g:=fun v => wt P ‖v‖ * hotSlice f R g v)
    ((hP.wt_meas.comp measurable_norm).mul (hotSlice_meas hf.meas R hg))
    (retained_meas hf.meas)] at hu'
  refine hu'.trans ?_
  rw [mul_assoc,invoice,← lintegral_const_mul' _ _ hc]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply lintegral_mono; intro p
  change (wt P ‖p.1‖ * hotSlice f R g p.1) * retained f p.2 ≤
     C * (ENNReal.ofReal (P (radius p)) * burnt f R g p)
  rw [mul_assoc,show hotSlice f R g p.1 * retained f p.2 = burnt f R g p from rfl,← mul_assoc C]
  by_cases hp : active f R g p
  · have hB := bath_ge hf.dim
    obtain ⟨hr,_,hx,hy⟩ := far_radius hD hD hp.pair
    exact mul_le_mul_of_nonneg_right (hu _ _ (by linarith [hp.1]) (by linarith)
      (by linarith) (by linarith [hp.1])) (zero_le _)
  · simp [inactive hp]

end P23081.V3

