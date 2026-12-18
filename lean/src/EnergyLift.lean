import SquareFatou
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def liftE (u : Vel d → ℝ) (x : Vel d) := ‖x‖ * u x

variable {u : ℕ → Vel d → ℝ} {v : Vel d → ℝ}

@[fun_prop] lemma liftE_meas (h : Measurable v) : Measurable (liftE v) := measurable_norm.mul h

lemma Gas.lift_sq {f : Vel d → ℝ} {H₀ : ℝ} (hf : Gas H₀ f) : SqInt (liftE (root f)) := by
  refine ⟨liftE_meas hf.root_sq.meas,?_⟩
  simp only [liftE,root,mul_pow,Real.sq_sqrt (hf.pos _)]
  exact hf.energyInt

lemma Gas.lift_cost {f : Vel d → ℝ} {H₀ : ℝ} (hf : Gas H₀ f) : sqCost (liftE (root f)) = d := by
  simpa only [sqCost,liftE,root,mul_pow,Real.sq_sqrt (hf.pos _),
    ENNReal.ofReal_mul (sq_nonneg _),dens] using hf.energyE

lemma Gas.lift_tail {f : Vel d → ℝ} {H₀ : ℝ} (hf : Gas H₀ f) (R : ℝ) :
    tail2 R (liftE (root f)) = tailEnergy R f := by
  apply lintegral_congr; intro x
  by_cases h : R < ‖x‖
  · rw [tailFn,indicator_of_mem (show x ∈ {x | R < ‖x‖} from h), if_pos h]
    simp only [liftE,root,mul_pow,Real.sq_sqrt (hf.pos x), ENNReal.ofReal_mul (sq_nonneg _)]
  · simp [tailFn,h]

lemma Strong2.lift_int (ht : Strong2 u v) (hu : ∀ n, SqInt (u n)) (hv : SqInt v)
    {C : ℝ≥0∞} (hc : C ≠ ⊤) (hb : ∀ n, sqCost (liftE (u n)) ≤ C) : SqInt (liftE v) := by
  obtain ⟨φ,hφ,h⟩ := ht.ae hu hv
  apply SqInt.of_cost (liftE_meas hv.meas)
  refine ne_top_of_le_ne_top hc (sqCost_limit (u:=fun n => liftE (u (φ n)))
    (fun n => liftE_meas (hu _).meas) ?_ (Eventually.of_forall fun n => hb _))
  filter_upwards [h] with x hx using hx.const_mul ‖x‖

lemma bulk_lift (R : ℝ) (v : Vel d → ℝ) :
    bulk R (liftE v) ≤ ENNReal.ofReal (R^2) * sqCost v := by
  rw [bulk,sqCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (Metric.closedBall 0 R) _)
  apply setLIntegral_mono' measurableSet_closedBall
  intro x hx
  have h : ‖x‖ ≤ R := by simpa using hx
  rw [liftE,mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  gcongr

theorem Strong2.lift (h : Strong2 u v) (hu : ∀ n, SqInt (u n)) (hv : SqInt v)
    (hi : ∀ n, SqInt (liftE (u n))) (hj : SqInt (liftE v))
    (ht : Tight2 (liftE ∘ u)) : Strong2 (liftE ∘ u) (liftE v) := by
  apply Strong2.of_cost hi hj
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  have he' := ENNReal.half_pos he.ne'
  obtain ⟨b,hb,hb'⟩ := small_coefficient (by finiteness : (2:ℝ≥0∞) ≠ ⊤) he'
  obtain ⟨r,_,hr⟩ := ht _ hb
  obtain ⟨s,_,hs⟩ := fixed_tight hj _ hb
  let R := max r s
  have hh := ENNReal.Tendsto.const_mul (h.cost hu hv) (Or.inr (ENNReal.ofReal_ne_top (r:=R^2)))
  rw [mul_zero] at hh
  filter_upwards [hr,hs,ENNReal.tendsto_nhds_zero.mp hh _ he'] with n hn hn' ht'
  rw [mass_split _ R]
  refine (add_le_add ?_ ?_).trans (ENNReal.add_halves ε).le
  · rw [show liftE (u n)-liftE v = liftE (u n - v) by ext; simp [liftE,mul_sub]]
    exact (bulk_lift _ _).trans ht'
  exact (tail2_diff (hi n) hj R).trans
    ((mul_le_mul_of_nonneg_left (add_le_add ((offBall_antitone _ (le_max_left r s)).trans hn)
      ((offBall_antitone _ (le_max_right r s)).trans hn')) (zero_le _)).trans hb')

end P23081.V3

