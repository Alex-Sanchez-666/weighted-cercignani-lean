import SpeedStable
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def SeparatedBand (d : ℕ) (γ : ℝ) (B : Kernel) :=
  ∃ (u : Dir d) (I : Set ℝ) (t : ℝ), 0 < t ∧ t ≤ π/2 ∧
    MeasurableSet I ∧ I ⊆ sector t ∧ 0 < arcMeasure u I ∧
    ∀ δ : ℝ, 0 < δ → ∃ m : ℝ, 0 < m ∧ ∀ r : ℝ, δ ≤ r → ∀ θ ∈ I, m * r^γ ≤ B r θ

lemma separated_charge {γ G m a r L H₀ : ℝ} {I : Set ℝ} {B : Kernel}
    {f : Vel d → ℝ} {v w : Vel d} {σ : Dir d}
    (h : ∀ s : ℝ, r ≤ s → ∀ θ ∈ I, m * s^γ ≤ B s θ) (hγ : |γ| ≤ G) (hm : 0 < m) (ha : 0 < a) (hr : 0 < r)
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
    (h _ hw.2.2 _ hp.1.2)
  rw [pointCharge,spikeRate,spikeField,indicator_of_mem (show v ∈ {x | spikeCut a L < f x} from hv),
    mul_mul_mul_comm, mul_assoc (ENNReal.ofReal m)]
  apply mul_le_mul _ _ (zero_le _) (zero_le _)
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hm.le]
    exact ENNReal.ofReal_le_ofReal hk
  · apply spike_jump ha hv _ (mul_nonneg (hf.pos _) (hf.pos _))
    · rw [sq]; exact mul_le_mul hl hl' (hf.pos _) ((hf.pos _).trans hl)
    · rw [mul_comm a]; exact mul_le_mul_of_nonneg_left hw.2.1 (hf.pos _)

theorem SeparatedBand.spikes {γ : ℝ} {B : Kernel} (hd : 2 ≤ d)
    (h : SeparatedBand d γ B) (H₀ : ℝ) : SpikeBound d H₀ γ B := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨u,I,t,ht,ht',hI,hi,hu,hb⟩ := h
  obtain ⟨a,r,ha,hr,c,hc,hcf,hp⟩ := positive_partners (d:=d) H₀
  obtain ⟨m,hm,hlo⟩ := hb r hr
  have hd' : 0 < arcMeasure u I * c / 2 := ENNReal.half_pos (by positivity)
  have he : 2 * excessCost d t ≠ ⊤ := by unfold excessCost; finiteness
  obtain ⟨L,hL,hB⟩ := largeLevel he hd'
  let E := (arcMeasure u I * c / 2) * spikeRate d |γ| m a r
  have ht₀ := zero_lt_one.trans_le (thermalFactor_one hd hr)
  have he₀ : E ≠ 0 := by unfold E spikeRate; positivity
  have hef : E ≠ ⊤ := by unfold E spikeRate; finiteness
  refine ⟨spikeCut a L,cut_two _ _,E⁻¹*4,by finiteness,?_⟩
  intro f hf
  have hi' (v : Vel d) :
      E * spikeField γ f (spikeCut a L) v ≤ ∫⁻ w, ∫⁻ σ, pointCharge B f v w σ ∂surf d := by
    unfold E; rw [mul_assoc]
    apply portion_charge (clear_meas hf.meas hI)
      (hf.clear_mass u hr ht ht' hI hi hcf (hp hf v) hL hB)
    exact fun _ _ h' => separated_charge hlo le_rfl hm ha hr hf h'
  rw [mul_assoc]
  apply le_trans (show spikeCost γ f (spikeCut a L) ≤ E⁻¹ * (E * spikeCost γ f (spikeCut a L))
    by rw [← mul_assoc,ENNReal.inv_mul_cancel he₀ hef,one_mul])
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [spikeCost,← lintegral_const_mul' _ _ hef,diss,← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  exact lintegral_mono hi'
end P23081.V3

