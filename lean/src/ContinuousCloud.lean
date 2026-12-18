import CloudIteration
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {T e : ℝ} {h : R3 → ℝ} {f : GasField}

lemma mild_step (hf : GasMild h e T f) {t : ℝ} (ht : t ∈ Icc 0 T) (x v : R3) :
    f t x v = gasStep h e T f t x v := by
  rw [gasStep,if_pos ht,hf.law t ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have heq : gasPlus f s = f s := by
    funext y w
    exact max_eq_left (hf.nonneg s ⟨hs.1.le,hs.2.trans ht.2⟩ y w)
  rw [heq]

lemma iter_dist (ht : GasTime T) (hp : GasProfile h) (he : ∀ v, |e*h v| ≤ 1/2)
    (hf : GasMild h e T f) (n : ℕ) :
    GasBound (f - gasIter h e T n) T (gasRadius*(1/2)^n) := by
  induction n with
  | zero => simpa only [gasIter,sub_zero,pow_zero,mul_one] using hf.control.bound
  | succ n ih =>
    have hR := gasRadiusPos
    have hu := gasStepDiff (D := gasRadius*(1/2)^n) (h:=h) (e:=e) ht hf.control
      (gasIterControl ht hp.smooth.continuous.measurable he n) (by positivity) ih
    intro t htu x v
    rw [pow_succ,← mul_assoc,mul_one_div]
    simp only [Pi.sub_apply,gasIter,mild_step hf htu x v]
    exact hu t htu x v

theorem continuous_cloud (ht : GasTime T) (hp : GasProfile h) (he : ∀ v, |e*h v| ≤ 1/2)
    (hf : GasMild h e T f) : Continuous (onFlight T f) := by
  have hu : TendstoUniformly (fun n => onFlight T (gasIter h e T n)) (onFlight T f) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hv : Tendsto (fun n : ℕ => gasRadius*(1/2)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul gasRadius
    filter_upwards [hv.eventually (gt_mem_nhds hε)] with n hn p
    rw [Real.dist_eq]
    have := gasRadiusPos
    exact lt_of_le_of_lt ((iter_dist ht hp he hf n p.1.val p.1.property p.2.1 p.2.2).trans
      (mul_le_of_le_one_right (by positivity) (flight_small (p.1.property.2.trans ht.small) _ _))) hn
  exact hu.continuous (Eventually.of_forall (iter_cont ht hp he))

end P23081.V3

