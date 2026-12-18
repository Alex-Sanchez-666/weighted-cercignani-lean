import SpikeJump
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def LowerBand (γ m : ℝ) (I : Set ℝ) (B : Kernel) :=
  ∀ r : ℝ, 0 < r → ∀ θ ∈ I, m * r^γ ≤ B r θ

def HasBand (d : ℕ) (γ : ℝ) (B : Kernel) :=
  ∃ (u : Dir d) (I : Set ℝ) (t m : ℝ), 0 < t ∧ t ≤ π/2 ∧ 0 < m ∧
    MeasurableSet I ∧ I ⊆ sector t ∧ 0 < arcMeasure u I ∧ LowerBand γ m I B

lemma Angular.has_band {b : ℝ → ℝ} (h : Angular d b) (γ : ℝ) :
    HasBand d γ (product γ b) := by
  obtain ⟨u⟩ := exists_dir h.dim
  obtain ⟨m,hm,hh⟩ := h.band u
  refine ⟨u,goodAngles b m,min m (π/2),m,lt_min hm (by positivity),
    min_le_right _ _,hm,good_meas h.meas m,?_,hh,?_⟩
  · intro θ hθ
    exact ⟨(min_le_left _ _).trans hθ.2.1,hθ.1.2⟩
  intro r hr θ hθ
  rw [product,if_pos hθ.1.2,mul_comm m]
  exact mul_le_mul_of_nonneg_left hθ.2.2 (by positivity)

def spikeField (γ : ℝ) (f : Vel d → ℝ) (A : ℝ) :=
  {v | A < f v}.indicator fun v =>
    ENNReal.ofReal ((max 1 ‖v‖)^γ) * ENNReal.ofReal (f v * log (f v))

def spikeCost (γ : ℝ) (f : Vel d → ℝ) (A : ℝ) := ∫⁻ v, spikeField γ f A v

lemma spikeField_meas {f : Vel d → ℝ} (hf : Measurable f) (γ A : ℝ) :
    Measurable (spikeField γ f A) := by
  apply Measurable.indicator _ (measurableSet_lt measurable_const hf)
  fun_prop

def pointCharge (B : Kernel) (f : Vel d → ℝ) (v w : Vel d) (σ : Dir d) :=
  ENNReal.ofReal (B ‖v-w‖ (angle (v-w) σ.val)) *
    jump (f v * f w) (f (out v w σ.val) * f (out v w (-σ.val)))

def spikeRate (d : ℕ) (G m a r : ℝ) :=
  (ENNReal.ofReal m * ENNReal.ofReal (((thermalFactor d r)^G)⁻¹)) * ENNReal.ofReal (a/4)

lemma LowerBand.charge {γ G m a r L H₀ : ℝ} {I : Set ℝ} {B : Kernel}
    {f : Vel d → ℝ} {v w : Vel d} {σ : Dir d}
    (h : LowerBand γ m I B) (hγ : |γ| ≤ G) (hm : 0 < m) (ha : 0 < a) (hr : 0 < r)
    (hf : Gas H₀ f) (hp : (w,σ) ∈ clearZone f v a r I L) :
    spikeRate d G m a r * spikeField γ f (spikeCut a L) v ≤ pointCharge B f v w σ := by
  by_cases hv : spikeCut a L < f v
  swap
  · simp [spikeField,hv]
  have hw : w ∈ partner f v a r := hp.1.1
  obtain ⟨hl,hl'⟩ := clear_outputs hp
  have hx := partner_lower hf.dim hr hγ hw
  have ht := zero_lt_one.trans_le (thermalFactor_one hf.dim hr)
  have hk := (mul_le_mul_of_nonneg_left hx hm.le).trans
    (h _ (hr.trans_le hw.2.2) _ hp.1.2)
  rw [pointCharge,spikeRate,spikeField,indicator_of_mem (show v ∈ {x | spikeCut a L < f x} from hv),
    mul_mul_mul_comm, mul_assoc (ENNReal.ofReal m)]
  apply mul_le_mul _ _ (zero_le _) (zero_le _)
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hm.le]
    exact ENNReal.ofReal_le_ofReal hk
  · apply spike_jump ha hv _ (mul_nonneg (hf.pos _) (hf.pos _))
    · rw [sq]; exact mul_le_mul hl hl' (hf.pos _) ((hf.pos _).trans hl)
    · rw [mul_comm a]; exact mul_le_mul_of_nonneg_left hw.2.1 (hf.pos _)

end P23081.V3

