import BeltMoments
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma tail2_weight (R : ℝ) (f : Density d) (hm : Measurable f) :
    tail2 R (liftE (root f)) ≤
      2 * (tailCost f (wt (power 2)) R + offBall R (envelope (d:=d) (power 0))) := by
  have ht := weighted_meas hm (power_profile 2).wt_meas
  rw [tail2,offBall,offBall,tailCost,tailFn,tailFn,lintegral_indicator (tailMeasSet _),
    lintegral_indicator (tailMeasSet _),← lintegral_add_left ht,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono; intro x
  have he : liftE (root f) x = ‖x‖ * deviation f x + ‖x‖ * √(maxwell x) := by
    rw [liftE,root,deviation]; ring
  dsimp only
  rw [he]
  refine (sum_sq_le _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (zero_le _))
  · rw [mul_pow,weighted,wt,power,rpow_two,ENNReal.ofReal_mul (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (zero_le _)
    exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _)
  · simp only [envelope,wt,power,rpow_zero,ENNReal.ofReal_one,one_mul,mul_pow,
      sq_sqrt (maxwell_pos x).le, ENNReal.ofReal_mul (sq_nonneg _),mm,le_refl]

lemma power_tail_anti (f : Density d) : Antitone (tailCost f (wt (power 2))) := by
  intro r s hrs
  exact lintegral_mono_set (fun _ h => hrs.trans_lt h)

variable {H₀ Γ : ℝ} {g v t : ℕ → ℝ} {u : ℕ → Density d} {J : ℕ → ℝ≥0∞}

theorem belt_energy (a : ∀ n, BeltData H₀ Γ (g n) (v n) (u n) (J n))
    (hl : ∀ n, J n ≤ baseH (u n)) (hj : Tendsto J atTop (𝓝 0)) :
    Tight2 (liftE ∘ root ∘ u) := by
  have hd := (a 0).gas.dim
  haveI : NeZero d := ⟨by omega⟩
  intro ε he
  obtain ⟨b,hb,hb'⟩ := small_coefficient (by finiteness : (2:ℝ≥0∞) ≠ ⊤) he
  obtain ⟨z,hz,hz'⟩ := small_coefficient (by finiteness : (2:ℝ≥0∞) ≠ ⊤) hb
  obtain ⟨C,hC,hc⟩ := belt_quadratic hd
  obtain ⟨e,he,he'⟩ := small_coefficient (by finiteness : C * (2+2) ≠ ⊤) hz
  obtain ⟨R,hR,K,hK,hk⟩ := belt_tail_absorb hd he
  obtain ⟨r,hr,hm⟩ := ((eventually_ge_atTop R).and (ENNReal.tendsto_nhds_zero.mp
    ((power_profile 0).envelope_decay (d:=d)) b hb)).exists
  refine ⟨r,hR.trans hr,?_⟩
  have hh := ENNReal.Tendsto.const_mul hj (Or.inr hK)
  rw [mul_zero] at hh
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hh _ hz] with n hn
  have hn' := (baseH_le _).trans (a n).gas.deviation_bound
  have hx := (hc (a n)).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((hl n).trans hn') hn') (zero_le _))
  have hu := (power_tail_anti (u n) hr).trans
    (hk (a n).bound (a n).gas (a n).angle.2 (a n).hard)
  refine (tail2_weight _ _ (a n).gas.meas).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hu.trans ?_) hm) (zero_le _)).trans hb')
  refine (add_le_add hn ((mul_le_mul_of_nonneg_left hx (zero_le _)).trans ?_)).trans
    ((le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans hz')
  rw [mul_comm e]
  exact (mul_le_mul_of_nonneg_left le_self_add (zero_le _)).trans he'

end P23081.V3

