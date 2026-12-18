import AngularIndices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν η γ H₀ a M : ℝ} {b : ℝ → ℝ}

theorem CountLaw.cost_index (h : CountLaw d b ν) (γ : ℝ) :
    PowerScale (K (beta d b) γ) (γ+ν) :=
  (h.cost.ramp γ).of_cmp ⟨(h.profiles γ).2.shift_cmp.2,(h.profiles γ).2.shift_cmp.1⟩

theorem CountLaw.gain_index (h : CountLaw d b ν) (γ : ℝ) (hu : η ≤ 2) :
    PowerScale (gain (beta d b) γ η) (γ+ν-2+(1-ν/2)*η) := by
  rcases hu.eq_or_lt with e|e
  · subst η
    rw [show γ+ν-2+(1-ν/2)*2 = γ by ring]
    exact (gaussian_gain h.second h.nonzero γ).scaling
  rw [show γ+ν-2+(1-ν/2)*η = (γ+η-2)+(1-η/2)*ν by ring]
  exact (h.count.sub_power (show 0 < 1-η/2 by linarith)).ramp (γ+η-2)

theorem CountLaw.sublevel_power (h : CountLaw d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (q : ℝ) :
    Controls {f : Density d | Gas H₀ f} (product γ b) (bracket q) ↔
    2 ≤ γ+ν ∧ q ≤ γ+ν-2 := by
  have hp := h.cost_index γ
  rw [h.exact_iff hg (bracket_radial q) h₀,hp.test,(bracket_power q).back,
    (scale_quotient hp).test]

theorem CountLaw.expo_power (h : CountLaw d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M)
    (q : ℝ) :
    Controls {f : Density d | expGas H₀ a η M f} (product γ b) (bracket q) ↔
    q ≤ γ+ν-2+(1-ν/2)*η := by
  rw [h.expo_iff hg (bracket_radial q) h₀ hx he hu hcap hM,
    (bracket_power q).back,(h.gain_index γ hu).test]

theorem Angular.cutoff_order_one (h : Angular 3 b) [IsFiniteMeasure (beta 3 b)]
    (h₀ : 0 < H₀) (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=3)) < ENNReal.ofReal M) :
    Controls {f : Density 3 | expGas H₀ a η M f} (product 1 b) (fun _ => 1) ↔ 1 ≤ η := by
  have hh := h.finite_law.expo_power (by norm_num : -((3:ℕ):ℝ) < (1:ℝ)) h₀ hx he hu hcap hM 0
  have hbr : bracket 0 = fun _ => 1 := by funext x; simp [bracket]
  rw [hbr,show (1:ℝ)+0-2+(1-0/2)*η=η-1 by ring,sub_nonneg] at hh
  exact hh

end P23081.V3

