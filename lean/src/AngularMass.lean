import ArcDensity
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def beta (d : ℕ) (b : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict front).withDensity (fun θ => ENNReal.ofReal (b θ * sin θ^(d-2)))

structure Angular (d : ℕ) (b : ℝ → ℝ) : Prop where
  dim : 2 ≤ d
  meas : Measurable b
  nonneg : ∀ θ ∈ front, 0 ≤ b θ
  second : Integrable (fun θ : ℝ => θ^2) (beta d b)
  nonzero : 0 < ∫ θ : ℝ, θ^2 ∂beta d b

lemma front_sub : front ⊆ Ioo 0 π := fun _ h => ⟨h.1,h.2.trans_lt (by linarith [pi_pos])⟩

variable {b : ℝ → ℝ} {r : ℝ}

lemma beta_ae (d : ℕ) (b : ℝ → ℝ) : ∀ᵐ θ ∂beta d b, θ ∈ front :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem front_meas)

def area (d : ℕ) := surf (d-1) univ
theorem area_pos (hd : 2 ≤ d) : 0 < area d := by
  haveI : NeZero (d-1) := ⟨by omega⟩
  exact (zero_lt_iff.mpr surf_mass)

theorem area_fin (d : ℕ) : area d ≠ ⊤ := surf_finite _

theorem beta_int (hd : 2 ≤ d) (hb : Measurable b) (k : Dir d)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f (arc (k,σ)) * foldB b (arc (k,σ)) ∂surf d) =
    area d * ∫⁻ θ, f θ ∂beta d b := by
  rw [arc_integral hd k (f:=fun θ => f θ * foldB b θ) (hf.mul (foldB_meas hb))]
  unfold area beta
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  congr 1
  let G := fun θ : ℝ => ENNReal.ofReal (b θ * sin θ^(d-2)) * f θ
  have he := setLIntegral_indicator (μ:=(volume : Measure ℝ)) (t:=Ioo 0 π) front_meas G
  rw [inter_eq_self_of_subset_left front_sub] at he
  refine Eq.trans ?_ he
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ; dsimp only [G,foldB]
  by_cases hh : θ ∈ front
  · rw [indicator_of_mem hh,indicator_of_mem hh,
      mul_comm (b θ),ENNReal.ofReal_mul (pow_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le _)]
    ac_rfl
  · simp [hh]

def zMass (d : ℕ) (b : ℝ → ℝ) (r : ℝ) := area d * ENNReal.ofReal (H (beta d b) r)

theorem Angular.mass (h : Angular d b) (k : Dir d) (r : ℝ) :
    (∫⁻ σ, draw b r (arc (k,σ)) ∂surf d) = zMass d b r := by
  refine (beta_int h.dim h.meas k (cost_meas r)).trans ?_
  unfold zMass H
  rw [ofReal_integral_eq_lintegral_ofReal (intH h.second r)
    (Eventually.of_forall fun θ => by change 0 ≤ min (1:ℝ) (r^2*θ^2); positivity)]
  rfl

theorem Angular.mass_pos (h : Angular d b) (hr : 0 < r) : 0 < zMass d b r :=
  ENNReal.mul_pos (area_pos h.dim).ne'
    (ENNReal.ofReal_pos.mpr (positive_cost h.second h.nonzero hr).1).ne'

theorem zMass_fin (d : ℕ) (b : ℝ → ℝ) (r : ℝ) : zMass d b r ≠ ⊤ :=
  ENNReal.mul_ne_top (area_fin d) ENNReal.ofReal_ne_top

end P23081.V3

