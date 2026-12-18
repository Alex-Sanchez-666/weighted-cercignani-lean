import GasConverges
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ γ a η B : ℝ} {f : ℕ → Vel d → ℝ} {b : ℝ → ℝ}

theorem Angular.zero_limit (h : Angular d b) (hs : Below (power 2) (K (beta d b) γ))
    (hf : ∀ n, Gas H₀ (f n))
    (hd : Tendsto (fun n => diss (product γ b) (f n)) atTop (𝓝 0)) :
    Strong2 (root ∘ f) (root maxwell) := by
  obtain ⟨C,hc,hb⟩ := h.rotation γ
  exact gas_converges hf ((h.energy_tight hs).lift hf hd) (gas_close hf hc (fun _ => hb) hd)

theorem Angular.exp_zero_limit (h : Angular d b) (ha : 0 < a) (hη : 0 < η)
    (hf : ∀ n, expGas H₀ a η B (f n))
    (hd : Tendsto (fun n => diss (product γ b) (f n)) atTop (𝓝 0)) :
    Strong2 (root ∘ f) (root maxwell) := by
  obtain ⟨C,hc,hb⟩ := h.rotation γ
  exact gas_converges (fun n => (hf n).1) (exp_tight_lift ha hη hf)
    (gas_close (fun n => (hf n).1) hc (fun _ => hb) hd)

end P23081.V3

