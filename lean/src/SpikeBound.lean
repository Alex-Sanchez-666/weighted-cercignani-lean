import BandSpikes
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma portion_charge {S : Set (BathPair d)} {c e : ℝ≥0∞} {F : Vel d → Dir d → ℝ≥0∞}
    (hS : MeasurableSet S) (hc : c ≤ mixed d S) (h : ∀ w σ, (w,σ) ∈ S → e ≤ F w σ) :
    c * e ≤ ∫⁻ w, ∫⁻ σ, F w σ ∂surf d := by
  apply le_trans (mul_le_mul_of_nonneg_right hc (zero_le _))
  rw [mul_comm,← setLIntegral_const,← lintegral_indicator hS,
    lintegral_prod _ (measurable_const.indicator hS).aemeasurable]
  apply lintegral_mono; intro w
  apply lintegral_mono; intro σ
  dsimp only
  by_cases hu : (w,σ) ∈ S
  · rw [indicator_of_mem hu]; exact h w σ hu
  rw [indicator_of_notMem hu]; exact zero_le _

theorem largeLevel {C ε : ℝ≥0∞} (hC : C ≠ ⊤) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ C * (ENNReal.ofReal L)⁻¹ ≤ ε := by
  obtain ⟨x,hx,hu⟩ := small_real hC he
  refine ⟨x⁻¹,by positivity,?_⟩
  rw [ENNReal.ofReal_inv_of_pos hx,inv_inv]
  exact hu

def SpikeBound (d : ℕ) (H₀ γ : ℝ) (B : Kernel) :=
  ∃ A : ℝ, 2 ≤ A ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {f : Vel d → ℝ}, Gas H₀ f → spikeCost γ f A ≤ C * diss B f

theorem HasBand.spikes {γ : ℝ} {B : Kernel} (hd : 2 ≤ d)
    (h : HasBand d γ B) (H₀ : ℝ) : SpikeBound d H₀ γ B := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨u,I,t,m,ht,ht',hm,hI,hi,hu,hb⟩ := h
  obtain ⟨a,r,ha,hr,c,hc,hcf,hp⟩ := positive_partners (d:=d) H₀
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
    exact fun _ _ h' => hb.charge le_rfl hm ha hr hf h'
  rw [mul_assoc]
  apply le_trans (show spikeCost γ f (spikeCut a L) ≤ E⁻¹ * (E * spikeCost γ f (spikeCut a L))
    by rw [← mul_assoc,ENNReal.inv_mul_cancel he₀ hef,one_mul])
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [spikeCost,← lintegral_const_mul' _ _ hef,diss,← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  exact lintegral_mono hi'

end P23081.V3

