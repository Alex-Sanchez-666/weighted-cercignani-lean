import VarySpin
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

variable {N : ℕ} {q : ℝ} {D : ℝ≥0∞}


structure BeltData (H₀ Γ γ ν : ℝ) (f : Density d) (D : ℝ≥0∞) : Prop where
  gas : Gas H₀ f
  range : γ ∈ Icc 0 Γ
  angle : ν ∈ Icc 0 2
  hard : 2 ≤ γ + ν
  bound : GrazingBound γ ν f D

lemma BeltData.fluct (a : BeltData H₀ Γ γ ν f D) : BeltBound γ ν (fluctPair f) D := by
  intro S hs
  rw [fluctuating_pair _ a.gas.pos]
  exact a.bound S hs

lemma belt_quadratic (hd : 2 ≤ d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {γ Γ ν H₀ : ℝ} {f : Density d} {D}, BeltData H₀ Γ γ ν f D →
      normCost f (wt (power 2)) ≤ C * (D + baseH f) := by
  obtain ⟨C,hC,hc⟩ := belt_tail hd 2
  exact ⟨C,hC,fun {_ _ _ _ _ _} a =>
    hc a.bound a.gas a.angle.2 (by norm_num) a.hard⟩

variable {g v t₀ : ℕ → ℝ} {u : ℕ → Density d} {J : ℕ → ℝ≥0∞}

theorem belt_close (a : ∀ n, BeltData H₀ Γ (g n) (v n) (u n) (J n))
    (hd : Tendsto J atTop (𝓝 0)) : SpinClose (fun n => rootPair (u n)) := by
  obtain ⟨C,hC,hc⟩ := belt_rotation (a 0).gas.dim
  have hs : VarySpin g (fun n => rootPair (u n)) := by
    intro ε he
    have hh := ENNReal.Tendsto.const_mul hd (Or.inr hC)
    rw [mul_zero] at hh
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hh _ he] with n hn
    intro Q
    exact (hc (a n).angle.1 (rootPair_meas (a n).gas.meas) (a n).bound Q).trans hn
  exact hs.close (fun n => (a n).range) (fun n => rootPair_meas (a n).gas.meas)
    (fun n => (a n).gas.root_sq.tensor (a n).gas.root_sq)
    (gas_ends fun n => (a n).gas) (same_small _)

end P23081.V3

