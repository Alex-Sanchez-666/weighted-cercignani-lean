import SpinEstimate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ : ℝ} {U V : ℕ → Phase d → ℝ}
theorem SpinFading.close (h : SpinFading γ U) (hm : ∀ n, Measurable (U n))
    (hv : ∀ n, SqInt (V n)) (he : Ends V) (hw : DifferenceSmall U V) :
    SpinClose V := by
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := small_coefficient (by finiteness : (4:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨t,ht,ht'⟩ := small_coefficient (by finiteness : (2:ℝ≥0∞) ≠ ⊤) hb
  obtain ⟨δ,R,hδ,hR,_,h₁⟩ := he t ht
  obtain ⟨C,hC,hk⟩ := kinetic_lower γ hδ hR
  obtain ⟨s,hs,hs'⟩ := small_coefficient hC hb
  filter_upwards [h s hs,h₁,ENNReal.tendsto_nhds_zero.mp hw t ht] with n hn hu ht
  intro Q
  have hi := spin_est hk hC (hv n).meas (hm n) Q
  rw [(((hv n).pull (collide_preserves Q)).sub (hv n)).cost] at hi
  apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
  refine hi.trans ((mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (zero_le _)).trans hb')
  · exact (mul_le_mul_of_nonneg_left ((hn Q).trans le_self_add) (zero_le _)).trans hs'
  · rw [← two_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add hu ht) (zero_le _)).trans ht'

def RotationBound (d : ℕ) (γ : ℝ) (B : Kernel) (C : ℝ≥0∞) :=
  ∀ F : Phase d → ℝ, Measurable F → ∀ Q : Iso d,
    spinCost (kinetic γ) F Q ≤ C * dirForm B F

theorem Angular.rotation {b : ℝ → ℝ} (ha : Angular d b) (γ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ RotationBound d γ (product γ b) C := ha.spin_control γ

lemma same_small {E : Type*} [MeasureSpace E] (u : ℕ → E → ℝ) : DifferenceSmall u u := by
  simp [DifferenceSmall,sqCost]

variable {H₀ : ℝ} {f : ℕ → Vel d → ℝ} {B : ℕ → Kernel} {C : ℝ≥0∞}

theorem gas_ends (h : ∀ n, Gas H₀ (f n)) : Ends (fun n => rootPair (f n)) :=
  tensor_ends (U:=fun n => root (f n)) (V:=fun n => root (f n))
    (fun n => (h n).root_sq) (fun n => (h n).root_sq)
    (A:=1) (B:=1) (fun n => (h n).root_mass.le) (fun n => (h n).root_mass.le)
    (gas_tight h) (gas_tight h) (gas_diffuse h)

theorem gas_close (h : ∀ n, Gas H₀ (f n)) (hc : C ≠ ⊤) (hb : ∀ n, RotationBound d γ (B n) C)
    (hd : Tendsto (fun n => diss (B n) (f n)) atTop (𝓝 0)) :
    SpinClose (fun n => rootPair (f n)) := by
  have hs : SpinFading γ (fun n => rootPair (f n)) := by
    intro ε he
    have hh := ENNReal.Tendsto.const_mul hd (Or.inr hc)
    rw [mul_zero] at hh
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hh _ he] with n hn
    intro Q
    exact (hb n _ (rootPair_meas (h n).meas) Q).trans
      ((mul_le_mul_of_nonneg_left (root_le (B n) (h n).pos) (zero_le _)).trans hn)
  exact hs.close (fun n => rootPair_meas (h n).meas)
    (fun n => (h n).root_sq.tensor (h n).root_sq) (gas_ends h) (same_small _)

end P23081.V3

