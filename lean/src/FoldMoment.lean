import SphereConvention
import PolarField
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def foldDensity (b : ℝ → ℝ) (θ : ℝ) := b θ + b (π-θ)

variable {b : ℝ → ℝ}

@[fun_prop] lemma fold_density_meas (hb : Measurable b) : Measurable (foldDensity b) :=
  hb.add (hb.comp (measurable_const.sub measurable_id))

lemma fold_density_pos (hb : ∀ θ ∈ Ioc 0 π, 0 ≤ b θ) (θ : ℝ) (ht : θ ∈ front) :
    0 ≤ foldDensity b θ := by
  have hh := front_sub ht
  exact add_nonneg (hb θ ⟨hh.1,hh.2.le⟩)
    (hb (π-θ) ⟨by linarith [hh.2],by linarith [hh.1]⟩)

theorem full_moment (h : FiniteAngular b) :
    Integrable (fun θ : ℝ => θ^2) (beta 3 (foldDensity b)) ∧
    angularMoment b = 2*π * ∫ θ : ℝ, θ^2 ∂beta 3 (foldDensity b) := by
  have hp := fold_density_pos h.pos
  have he : (fun θ => polarWeight 3 (foldDensity b) θ * θ^2) = fun θ => θ^2 * folded b θ := by
    ext θ
    norm_num [polarWeight,foldDensity,folded,mul_comm]
  rw [polar_int_iff 3 (fold_density_meas h.meas) hp,
    polar_int_eq 3 (fold_density_meas h.meas) hp,he]
  exact ⟨h.angular,rfl⟩

theorem kernel_angular (K : P23081.Kernel) : Angular 3 (foldDensity K.b) := by
  have h : FiniteAngular K.b := ⟨K.meas,K.pos,K.angular⟩
  obtain ⟨hi,he⟩ := full_moment h
  refine ⟨by norm_num,fold_density_meas K.meas,fold_density_pos K.pos,hi,?_⟩
  have hp : 0 < angularMoment K.b := mul_pos (by positivity) K.active
  rw [he] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end P23081.V3

