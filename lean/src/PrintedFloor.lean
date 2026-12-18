import PrintedMoment
import CoupledSuffices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
structure PrintedFloor (d : ℕ) (b : Kernel) : Prop where
  dim : 2 ≤ d
  meas : Measurable (uncurry b)
  nonneg : ∀ r : ℝ, 0 < r → ∀ θ ∈ front, 0 ≤ b r θ
  finite : ∀ r : ℝ, 0 < r → IntegrableOn (fun θ => polarWeight d (b r) θ * θ^2) front
  bound : ∃ T : ℝ, 0 < T ∧ ∀ r : ℝ, 0 < r → secondMass d (b r) ≤ T
  lower : ∃ (I : Set ℝ) (t m : ℝ), 0 < t ∧ 0 < m ∧ MeasurableSet I ∧
    0 < volume I ∧ I ⊆ sector t ∧ ∀ r : ℝ, 0 < r → ∀ θ ∈ I, m ≤ polarWeight d (b r) θ

variable {b : Kernel}

theorem PrintedFloor.floor (h : PrintedFloor d b) : AngularFloor d b := by
  have hm : ∀ r, Measurable (b r) := fun _ =>
    h.meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨⟨h.meas,?_⟩,?_,h.lower⟩
  · intro r hr
    obtain ⟨I,t,m,ht,hp,-,hv,hs,hl⟩ := h.lower
    apply angular_of_set h.dim (hm r) (h.nonneg r hr) (h.finite r hr) hv
    · exact fun θ hθ => ⟨ht.trans_le (hs hθ).1,(hs hθ).2⟩
    · exact fun θ hθ => (hp.trans_le (hl r hr θ hθ)).ne'
  obtain ⟨T,hT,hu⟩ := h.bound
  refine ⟨T,hT,fun r hr => ?_⟩
  rw [polar_int_eq d (hm r) (h.nonneg r hr)]
  exact hu r hr

def fromPolar (d : ℕ) (p : Kernel) : Kernel := fun r θ => p r θ / sin θ^(d-2)

theorem fromPolar_meas (d : ℕ) {p : Kernel} (hm : Measurable (uncurry p)) :
    Measurable (uncurry (fromPolar d p)) :=
  hm.div (measurable_snd.sin.pow_const _)

theorem fromPolar_eq (d : ℕ) (p : Kernel) (r : ℝ) {θ : ℝ} (ht : θ ∈ front) :
    polarWeight d (fromPolar d p r) θ = p r θ :=
  div_mul_cancel₀ _ (pow_ne_zero _ (Real.sin_pos_of_mem_Ioo (front_sub ht)).ne')

end P23081.V3

