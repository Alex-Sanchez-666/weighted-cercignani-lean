import EntropyCharges
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {B : Kernel} {γ : ℝ}

theorem HasBand.rotation (hd : 2 ≤ d) (h : HasBand d γ B) (hB : Measurable (uncurry B)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ RotationBound d γ B C := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨u,I,t,m,_,_,hm,hI,_,hu,hb⟩ := h
  let a := I.indicator (fun _ => ENNReal.ofReal m)
  have ha : Measurable a := measurable_const.indicator hI
  have hp : ∀ θ ∈ I, ENNReal.ofReal m ≤ a θ :=
    fun _ hθ => (indicator_of_mem hθ (fun _ => ENNReal.ofReal m)).ge
  have hg := uniform_of_patch ha (gap_patches hd ha hI (ENNReal.ofReal_pos.mpr hm)
    ENNReal.ofReal_ne_top hp u hu)
  refine spin_estimate hB (g:=kinetic γ) (by unfold kinetic; fun_prop) ha ?_ hg
  intro r hr θ
  by_cases hθ : θ ∈ I
  · rw [kinetic,show a θ = ENNReal.ofReal m from indicator_of_mem hθ _,mul_comm,
      ← ENNReal.ofReal_mul hm.le]
    exact ENNReal.ofReal_le_ofReal (hb r hr θ hθ)
  simp [a,hθ]

end P23081.V3

