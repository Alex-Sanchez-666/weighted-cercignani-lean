import AngularCosts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {X : Set (Density d)} {B : Kernel} {W P Q D : ℝ → ℝ} {H₀ γ : ℝ}

theorem controls_of_upper {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (h : ∀ f ∈ X, entropy W f ≤ k * diss B f) : Controls X B W := by
  have hp : 0 < k+1 := by positivity
  have hh : k+1 ≠ ⊤ := by finiteness
  refine ⟨(k+1)⁻¹,ENNReal.inv_pos.mpr hh,ENNReal.inv_ne_top.mpr hp.ne',?_⟩
  intro f hf
  rw [ENNReal.inv_mul_le_iff hp.ne' hh]
  exact (h f hf).trans (mul_le_mul_of_nonneg_right le_self_add (zero_le _))

def TailCharge (X : Set (Density d)) (B : Kernel) (Q D : ℝ → ℝ) :=
  ∃ R : ℝ, 1 ≤ R ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f ∈ X,
    ∃ g : Vel d → ℝ, Measurable g ∧ (∀ v, 0 ≤ g v) ∧
      (∀ A : ℝ, 2 ≤ A → RatioBound f g R A D) ∧ fund Q R f g ≤ C * diss B f

theorem three_costs (hy : ∀ f ∈ X, Gas H₀ f)
    (hw : Radial W) (hP : Profile P) (hQ : Profile Q)
    (hd : CostBounds P Q D γ) (h : Below W (quotientCost Q))
    (hs : StrongStable (fixedClass B X) P) (ht : TailCharge X B Q D)
    (hu : SpikeBound d H₀ γ B) : Controls X B W := by
  obtain ⟨k,hk⟩ := hd.fit hw hP hQ h
  obtain ⟨K,hK,h₁⟩ := hs
  obtain ⟨R,_,J,hJ,h₂⟩ := ht
  obtain ⟨A,hA,L,hL,h₃⟩ := hu
  apply controls_of_upper (k:=ENNReal.ofReal (4*coreFee d A R*k) * K +
    ENNReal.ofReal (coreFee d A R*k) * J + ENNReal.ofReal k * L) (by finiteness)
  intro f hf
  have hx := hy f hf
  obtain ⟨g,hg,hg',hr,hh⟩ := h₂ f hf
  apply le_trans (hk.entropy (fun _ hx => (hw.positive _ hx).le) hP hQ
    (hr A hA) hd.low hA hx.pos hg' hx.meas hg)
  rw [add_mul,add_mul,mul_assoc _ K,mul_assoc _ J,mul_assoc _ L]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h₁ (B:=B) (f:=f) ⟨rfl,hf⟩) (zero_le _))
    (mul_le_mul_of_nonneg_left hh (zero_le _)))
    (mul_le_mul_of_nonneg_left (h₃ hx) (zero_le _))

end P23081.V3

