import SignedLocal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : Vel d → ℝ} {b : ℝ → ℝ} {γ : ℝ}

lemma signed_spin (g : Vel d → ℝ) (γ : ℝ) (Q : Iso d) :
    spinCost (kinetic γ) (variation (perturb g) anchorM) Q ≤
      spinCost (kinetic γ) (changePair g) Q := by
  have he (p : Phase d) : variation (perturb g) anchorM p =
      tensor2 bell bell p * changePair g p := by
    simp only [changePair,perturb,anchorM,variation,tensor2,root,Pi.add_apply]; ring
  apply lintegral_mono; intro p
  dsimp only [deltaSq]
  rw [he,he,bell_collide,← mul_sub,mul_pow]
  have hh : tensor2 bell bell p ≤ 1 :=
    mul_le_one₀ (bell_one _) (bell_pos _).le (bell_one _)
  have hp : 0 ≤ tensor2 bell bell p := mul_nonneg (bell_pos _).le (bell_pos _).le
  exact mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hp hh))) (zero_le _)

theorem Angular.signed_close (h : Angular d b) {u : ℕ → Vel d → ℝ}
    (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (perturb (u n)) ≤ 1)
    (ht : Tight2 (perturb ∘ u)) (hd : ∀ n,
      dirForm (product γ b) (changePair (u n)) ≤ stepFee n) :
    SpinClose (fun n => variation (perturb (u n)) anchorM) := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨C,hC,hc⟩ := h.rotation γ
  have hi n := (hu n).damp.variation anchorM_sq
  have he := variation_ends (u:=perturb ∘ u) (fun n => (hu n).damp) hb ht anchorM_sq
    (fixed_diffuse (fun x => (anchorM_bound x).trans (maxwell_one x)))
  have hs : SpinFading γ (fun n => variation (perturb (u n)) anchorM) := by
    intro ε hε
    have hh := ENNReal.Tendsto.const_mul stepFee_decay (Or.inr hC)
    rw [mul_zero] at hh
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hh _ hε] with n hn
    intro Q
    exact (signed_spin _ γ Q).trans ((hc _ (changePair_meas (hu n).meas) Q).trans
      ((mul_le_mul_of_nonneg_left (hd n) (zero_le _)).trans hn))
  exact hs.close (fun n => (hi n).meas) hi he (same_small _)

end P23081.V3

