import ThermalContradiction
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev Regime (d : ℕ) := Kernel → (Vel d → ℝ) → Prop
def scaleH (B : Kernel) (f : Vel d → ℝ) := diss B f + baseH f

def CoreBound (X : Regime d) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {B f}, X B f → sqCost (liftE (localRoot f)) ≤ C * scaleH B f

def ErrorBound (X : Regime d) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {B f}, X B f → ∀ L : ℝ, 1 ≤ L →
    errorMass f ≤ C * (ENNReal.ofReal L * scaleH B f + ENNReal.ofReal ((L^2)⁻¹))

def WeightedBound (X : Regime d) (P : ℝ → ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {B f}, X B f → normCost f (wt P) ≤ C * scaleH B f

def EnergyBound (X : Regime d) :=
  ∀ (B : ℕ → Kernel) (f : ℕ → Vel d → ℝ), (∀ n, X (B n) (f n)) →
    Tendsto (fun n => diss (B n) (f n)) atTop (𝓝 0) → Tight2 (liftE ∘ root ∘ f)

def BaseStable (X : Regime d) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {B f}, X B f → baseH f ≤ C * diss B f

structure StabilityData (X : Regime d) (H₀ γ : ℝ) : Prop where
  gas : ∀ {B f}, X B f → Gas H₀ f
  rotate : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {B f}, X B f → RotationBound d γ B C
  energy : EnergyBound X
  core : CoreBound X
  error : ErrorBound X

lemma tail_cheb (v : Vel d → ℝ) {R : ℝ} (hR : 0 < R) :
    tail2 R v ≤ ENNReal.ofReal ((R^2)⁻¹) * sqCost (liftE v) := by
  rw [sqCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  by_cases h : R < ‖x‖
  · dsimp only
    rw [tailFn,indicator_of_mem (show x ∈ {x | R < ‖x‖} from h),liftE,mul_pow,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (R^2)⁻¹), ← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply le_mul_of_one_le_left (sq_nonneg _)
    rw [← div_eq_inv_mul,one_le_div (by positivity)]
    gcongr
  simp [tailFn,h]

lemma tight_of_lift {u : ℕ → Vel d → ℝ} {C : ℝ≥0∞} (hc : C ≠ ⊤)
    (h : ∀ n, sqCost (liftE (u n)) ≤ C) : Tight2 u := by
  intro ε he
  have hh := ENNReal.tendsto_ofReal ((tendsto_pow_atTop
    (by norm_num : 2 ≠ 0) (α:=ℝ)).inv_tendsto_atTop)
  rw [ENNReal.ofReal_zero] at hh
  have ht := ENNReal.Tendsto.mul_const hh (Or.inr hc)
  rw [zero_mul] at ht
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop 1).and (ENNReal.tendsto_nhds_zero.mp ht _ he)).exists
  refine ⟨R,hR,Eventually.of_forall fun n => ?_⟩
  exact (tail_cheb _ (by linarith : 0 < R)).trans
    ((mul_le_mul_of_nonneg_left (h n) (zero_le _)).trans hr)

end P23081.V3

