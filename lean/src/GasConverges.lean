import GasLimit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ a η B γ : ℝ} {f : ℕ → Vel d → ℝ} {b : Kernel}

theorem TailSmall.lift (hs : TailSmall b (fun (g : Vel d → ℝ) R => tailEnergy R g))
    (h : ∀ n, Gas H₀ (f n)) (hd : Tendsto (fun n => diss b (f n)) atTop (𝓝 0)) :
    Tight2 (liftE ∘ root ∘ f) := by
  intro ε he
  have he' := ENNReal.half_pos he.ne'
  obtain ⟨R,hR,C,hC,hc⟩ := hs _ he'
  refine ⟨R,hR,?_⟩
  have ht := ENNReal.Tendsto.const_mul hd (Or.inr hC)
  rw [mul_zero] at ht
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht _ he'] with n hn
  rw [comp_apply,comp_apply,(h n).lift_tail]
  exact (hc R le_rfl (h n)).trans ((add_le_add hn le_rfl).trans (ENNReal.add_halves _).le)

lemma exp_tight_power (ha : 0 < a) (hη : 0 < η) (h : ∀ n, expGas H₀ a η B (f n)) (k : ℕ)
    {ε : ℝ≥0∞} (he : 0 < ε) : ∃ R : ℝ, 1 ≤ R ∧ ∀ n,
    offBall R (fun x => ENNReal.ofReal (‖x‖^k) * dens (f n) x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := exponential_power ha hη (k+1)
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (C/R) * ENNReal.ofReal B) atTop (𝓝 0) := by
    have hv := (ENNReal.continuous_ofReal.tendsto 0).comp
      ((tendsto_const_nhds (x:=C)).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    simpa only [comp_def,ENNReal.ofReal_zero,zero_mul] using
      ENNReal.Tendsto.mul_const hv (Or.inr (ENNReal.ofReal_ne_top (r:=B)))
  obtain ⟨R,hR,hh⟩ := ((eventually_ge_atTop 1).and (ENNReal.tendsto_nhds_zero.mp ht _ he)).exists
  refine ⟨R,hR,fun n => ?_⟩
  have hR' : 0 < R := by linarith
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h n).2 (zero_le _)).trans hh)
  rw [moment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  by_cases hx : R < ‖x‖
  · have hu : ‖x‖^k ≤ C/R * exp (a*‖x‖^η) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hR']
      refine (mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ ‖x‖^k)).trans ?_
      rw [← pow_succ]
      exact hc _ (hR.trans hx.le)
    dsimp only
    rw [tailFn,indicator_of_mem (show x ∈ {x | R < ‖x‖} from hx),dens,
      ENNReal.ofReal_mul (exp_pos _).le,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ C/R)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hu) (zero_le _)
  simp [tailFn,hx]

theorem exp_tight_lift (ha : 0 < a) (hη : 0 < η) (h : ∀ n, expGas H₀ a η B (f n)) :
    Tight2 (liftE ∘ root ∘ f) := by
  intro ε he
  obtain ⟨R,hR,hh⟩ := exp_tight_power ha hη h 2 he
  refine ⟨R,hR,Eventually.of_forall fun n => ?_⟩
  rw [comp_apply,comp_apply,(h n).1.lift_tail,energy_far _ hR]
  refine le_trans ?_ (hh n)
  apply lintegral_mono; intro x
  by_cases hx : R < ‖x‖
  · simp only [tailFn,indicator_of_mem (show x ∈ {x | R < ‖x‖} from hx),
      wt,power,Real.rpow_two,max_eq_right (hR.trans hx.le),le_refl]
  simp [tailFn,hx]

theorem gas_converges (hf : ∀ n, Gas H₀ (f n)) (he : Tight2 (liftE ∘ root ∘ f))
    (hs : SpinClose (rootPair ∘ f)) : Strong2 (root ∘ f) (root maxwell) := by
  unfold Strong2
  apply tendsto_of_subseq_tendsto
  intro g hg
  obtain ⟨k,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hg
  let φ := g ∘ k
  obtain ⟨ψ,hψ,ht⟩ := root_to_M (f:=f ∘ φ) (fun n => hf _) (he.subseq hφ) (hs.subseq hφ)
  exact ⟨k ∘ ψ,ht⟩

end P23081.V3

