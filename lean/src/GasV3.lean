import ThresholdV3
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace P23081.V3

abbrev Vel (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Density (d : ℕ) := Vel d → ℝ
abbrev Kernel := ℝ → ℝ → ℝ
variable {d : ℕ}
def maxwell (v : Vel d) : ℝ := (2*π)^(-(d:ℝ)/2) * exp (-‖v‖^2/2)
def phi (x : ℝ) := x * log x - x + 1
def entropy (W : ℝ → ℝ) (f : Density d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (W ‖v‖ * maxwell v * phi (f v / maxwell v))
def bracket (q r : ℝ) := (1 + r^2)^(q/2)
structure Gas (H₀ : ℝ) (f : Density d) : Prop where
  dim : 2 ≤ d
  cap : 0 < H₀
  meas : Measurable f
  pos : ∀ v, 0 ≤ f v
  massInt : Integrable f
  mass : ∫ v, f v = 1
  momInt : Integrable (fun v => f v • v)
  mom : ∫ v, f v • v = (0 : Vel d)
  energyInt : Integrable (fun v => ‖v‖^2 * f v)
  energy : ∫ v, ‖v‖^2 * f v = (d : ℝ)
  capH : entropy (power 0) f ≤ ENNReal.ofReal H₀
def moment (a η : ℝ) (f : Density d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (exp (a * ‖v‖^η) * f v)
def expGas (H₀ a η B : ℝ) (f : Density d) :=
  Gas H₀ f ∧ moment a η f ≤ ENNReal.ofReal B

def jump (x y : ℝ) : ℝ≥0∞ :=
  if x = y then 0 else if x = 0 ∨ y = 0 then ⊤
  else ENNReal.ofReal ((x-y) * log (x/y))

def angle (u σ : Vel d) := arccos (inner ℝ u σ / ‖u‖)
def out (v w σ : Vel d) := (2:ℝ)⁻¹ • (v+w) + (‖v-w‖/2) • σ
def diss (B : Kernel) (f : Density d) : ℝ≥0∞ :=
  (4 : ℝ≥0∞)⁻¹ * ∫⁻ v, ∫⁻ w, ∫⁻ σ,
    ENNReal.ofReal (B ‖v-w‖ (angle (v-w) σ)) *
    jump (f v * f w) (f (out v w σ) * f (out v w (-σ)))
    ∂(volume : Measure (Vel d)).toSphere
def product (γ : ℝ) (b : ℝ → ℝ) : Kernel :=
  fun r θ => if θ ≤ π/2 then r^γ * b θ else 0

def Controls (X : Set (Density d)) (B : Kernel) (W : ℝ → ℝ) :=
  ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ f ∈ X, c * entropy W f ≤ diss B f

theorem diss_order {B B' : Kernel} (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ r θ, a * B r θ ≤ B' r θ) (f : Density d) :
    ENNReal.ofReal a * diss B f ≤ diss B' f := by
  unfold diss
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le _)
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono
  intro v
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono
  intro w
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono
  intro σ
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (h _ _)) (zero_le _)

theorem Controls.change {X : Set (Density d)} {B B' : Kernel} {W : ℝ → ℝ}
    (hc : Controls X B W) {a : ℝ} (ha : 0 < a)
    (h : ∀ r θ, a * B r θ ≤ B' r θ) : Controls X B' W := by
  obtain ⟨c,hc,cf,hc'⟩ := hc
  refine ⟨ENNReal.ofReal a * c, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha).ne' hc.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top cf, ?_⟩
  intro f hf
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hc' f hf) (zero_le _)).trans (diss_order a ha.le h f)
end P23081.V3
