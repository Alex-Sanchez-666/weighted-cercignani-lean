import OrdinaryNecessary
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {γ H₀ : ℝ} {W p : ℝ → ℝ}

theorem AngularFamily.ordinary_only (ha : AngularFamily d b) (hb : SecondBound d b)
    (hg : -(d:ℝ) < γ) (hK : Profile (rawK d b γ)) (hw : Radial W) (h₀ : 0 < H₀)
    (h : Controls {f : Density d | Gas H₀ f} (coupled γ b) W) :
    Below (power 2) (rawK d b γ) ∧ Below W (quotientCost (rawK d b γ)) := by
  obtain ⟨n,hn⟩ := (log_charge d b).price_bound ha hg (ha.mild_K hb hK)
  exact ordinary_necessary ha hK hn hw h₀ h

theorem AngularFloor.ordinary_iff (ha : AngularFloor d b)
    (hg : -(d:ℝ) < γ) (hA : Profile (rawA d b γ)) (hK : Profile (rawK d b γ))
    (hw : Radial W) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (coupled γ b) W ↔
    Below (power 2) (rawK d b γ) ∧ Below W (quotientCost (rawK d b γ)) := by
  exact ⟨ha.law.ordinary_only ha.bounded hg hK hw h₀,
    fun h => ha.free_suffices hA hK hw h.1 h.2 H₀⟩

theorem Angular.exact_iff (ha : Angular d p) (hg : -(d:ℝ) < γ)
    (hw : Radial W) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (product γ p) W ↔
    Below (power 2) (K (beta d p) γ) ∧ Below W (quotientCost (K (beta d p) γ)) := by
  refine ⟨?_,fun h => ha.exact_suffices hw h.1 h.2 H₀⟩
  intro h
  have hK := (ha.profiles γ).2
  obtain ⟨hl,hr⟩ := ha.family.ordinary_only ha.bounded hg hK hw h₀ h
  exact ⟨hl.trans hK.shift_cmp.1,hr.trans hK.shift_cmp.1.quotient⟩

end P23081.V3

