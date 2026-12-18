import ArcVolume
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure AngularFloor (d : ℕ) (b : Kernel) : Prop where
  law : AngularFamily d b
  bounded : SecondBound d b
  floor : ∃ (I : Set ℝ) (t m : ℝ), 0 < t ∧ 0 < m ∧ MeasurableSet I ∧
    0 < volume I ∧ I ⊆ sector t ∧
    ∀ r : ℝ, 0 < r → ∀ θ ∈ I, m ≤ b r θ * sin θ^(d-2)

variable {b : Kernel} {W : ℝ → ℝ} {γ a η : ℝ}

theorem AngularFloor.has_band (h : AngularFloor d b) (γ : ℝ) :
    HasBand d γ (coupled γ b) := by
  obtain ⟨I,t,m,ht,hm,hI,hv,hs,hb⟩ := h.floor
  obtain ⟨u⟩ := exists_dir h.law.dim
  obtain ⟨θ,hθ⟩ := nonempty_of_measure_ne_zero hv.ne'
  have hp := (hs hθ).1.trans (hs hθ).2
  refine ⟨u,I,t,m,ht,hp,hm,hI,hs,?_,?_⟩
  · have hx := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
    have hy := area_pos h.law.dim
    exact lt_of_lt_of_le (by positivity) (arcVolume_lower h.law.dim u ht hI hs)
  intro r hr θ hθ
  have he : θ ∈ front := ⟨ht.trans_le (hs hθ).1,(hs hθ).2⟩
  have hn := sin_pos_of_pos_of_lt_pi he.1 (front_sub he).2
  rw [coupled,product,if_pos he.2,mul_comm m]
  exact mul_le_mul_of_nonneg_left ((hb r hr θ hθ).trans
    (mul_le_of_le_one_right ((h.law.each _ hr).nonneg θ he)
      (pow_le_one₀ hn.le (sin_le_one _)))) (by positivity)

theorem AngularFloor.free_suffices (h : AngularFloor d b)
    (hA : Profile (rawA d b γ)) (hK : Profile (rawK d b γ))
    (hw : Radial W) (hk : Below (power 2) (rawK d b γ))
    (hu : Below W (quotientCost (rawK d b γ))) (H₀ : ℝ) :
    Controls {f : Density d | Gas H₀ f} (coupled γ b) W :=
  h.law.ordinary_sufficient h.bounded (h.has_band γ) hA hK hw hk hu H₀

theorem AngularFloor.exp_suffices (h : AngularFloor d b)
    (hA : Profile (rawA d b γ)) (hQ : Profile (rawQ d b (momentCost η) γ))
    (hw : Radial W) (ha : 0 < a) (hη : 0 < η) (he : η ≤ 2)
    (hu : Below W (quotientCost (rawQ d b (momentCost η) γ))) (H₀ M : ℝ) :
    Controls {f : Density d | expGas H₀ a η M f} (coupled γ b) W :=
  h.law.exponential_sufficient h.bounded (h.has_band γ) hA hQ hw ha hη he hu H₀ M

end P23081.V3

