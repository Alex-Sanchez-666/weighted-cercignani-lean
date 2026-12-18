import PrintedPolar
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace P23081.Alignment
open P23081.V3
variable {d : ℕ}

/- The final sentence of Theorem 1.1, also for kernels depending on the
   individual velocities and the outgoing direction. Compare after folding
   on the same collision space as the manuscript. -/
abbrev CollisionWeight (d : ℕ) := Vel d → Vel d → Vel d → ℝ

def asCollision (d : ℕ) (B : V3.Kernel) : CollisionWeight d :=
  fun v w σ => B ‖v - w‖ (V3.angle (v - w) σ)

def collisionD (K : CollisionWeight d) (f : Density d) : ℝ≥0∞ :=
  (4 : ℝ≥0∞)⁻¹ * ∫⁻ v, ∫⁻ w, ∫⁻ σ, ENNReal.ofReal (K v w σ) *
    V3.jump (f v * f w) (f (V3.out v w σ) * f (V3.out v w (-σ)))
    ∂(volume : Measure (Vel d)).toSphere

theorem agrees (B : V3.Kernel) (f : Density d) :
    collisionD (asCollision d B) f = V3.diss B f := rfl

def collisionControls (S : Set (Density d)) (K : CollisionWeight d) (W : ℝ → ℝ) :=
  ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ f ∈ S, c * V3.entropy W f ≤ collisionD K f

theorem compareAE {K J : CollisionWeight d} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ v ∂volume, ∀ᵐ w ∂volume, ∀ᵐ (σ : V3.Dir d) ∂(volume : Measure (Vel d)).toSphere,
      a * K v w σ ≤ J v w σ) (f : Density d) :
    ENNReal.ofReal a * collisionD K f ≤ collisionD J f := by
  unfold collisionD
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le _)
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono_ae
  filter_upwards [h] with v hv
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono_ae
  filter_upwards [hv] with w hw
  refine le_trans (lintegral_const_mul_le _ _) ?_
  apply lintegral_mono_ae
  filter_upwards [hw] with σ hs
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hs) (zero_le _)

theorem transferAE {K J : CollisionWeight d} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ v ∂volume, ∀ᵐ w ∂volume, ∀ᵐ (σ : V3.Dir d) ∂(volume : Measure (Vel d)).toSphere,
      a * K v w σ ≤ J v w σ) {S : Set (Density d)} {W : ℝ → ℝ}
    (hc : collisionControls S K W) : collisionControls S J W := by
  obtain ⟨c, hp, hf, hc⟩ := hc
  refine ⟨ENNReal.ofReal a * c, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha).ne' hp.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, ?_⟩
  intro f hS
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hc f hS) (zero_le _)).trans (compareAE ha h f)

theorem comparableCriterion {b : ℝ → ℝ} {ν j γ H₀ : ℝ} (hb : PrintedPolar d b ν j)
    (hg : -(d : ℝ) < γ) (h₀ : 0 < H₀) (q : ℝ) (K : CollisionWeight d)
    {m M₀ : ℝ} (hm : 0 < m) (hM : 0 < M₀)
    (h : ∀ᵐ v ∂volume, ∀ᵐ w ∂volume, ∀ᵐ (σ : V3.Dir d) ∂(volume : Measure (Vel d)).toSphere,
      m * asCollision d (V3.product γ b) v w σ ≤ K v w σ ∧
      K v w σ ≤ M₀ * asCollision d (V3.product γ b) v w σ) :
    collisionControls {f : Density d | Gas H₀ f} K (V3.bracket q) ↔
    2 ≤ γ + ν ∧ q ≤ γ + ν - 2 := by
  rw [← hb.main hg h₀ q]
  change _ ↔ collisionControls {f : Density d | Gas H₀ f} (asCollision d (V3.product γ b)) (V3.bracket q)
  constructor
  · apply transferAE (inv_pos.mpr hM)
    filter_upwards [h] with v hv
    filter_upwards [hv] with w hw
    filter_upwards [hw] with σ hs
    exact (inv_mul_le_iff₀ hM).mpr hs.2
  apply transferAE hm
  filter_upwards [h] with v hv
  filter_upwards [hv] with w hw
  filter_upwards [hw] with σ hs
  exact hs.1

#print axioms agrees
#print axioms compareAE
#print axioms transferAE
#print axioms comparableCriterion
end P23081.Alignment
end
