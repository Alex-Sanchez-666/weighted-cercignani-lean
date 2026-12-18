import PowerSpread
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

variable {N : ℕ} {q : ℝ} {D : ℝ≥0∞}

lemma power_weights (d : ℕ) (hq : q ∈ Icc 0 (N:ℝ)) (n : ℝ≥0∞) (hL : 1 ≤ L) :
    TailWeights (capWt (power q) n) (bandWt (power q) n L)
      (residual (d:=d) N (8*L)) (spreadFee N) L (8*L) := by
  constructor
  · intro x r hx hr ht
    rw [bandWt,indicator_of_mem (show r ∈ Ici (4*L) from (by linarith : 4*L ≤ r))]
    exact close_power hq _ (by linarith) (by linarith) (by linarith)
  · intro x r hr hx ht
    rw [bandWt,indicator_of_mem (show r ∈ Ici (4*L) from (by linarith : 4*L ≤ r))]
    exact close_power hq _ (by linarith) (by linarith) (by linarith)
  · intro v y r hr hx _ hy
    exact remote_power hq d n L (8*L) (by linarith) v y r hr hx hy
  · intro r _ hr
    exact indicator_of_notMem (show r ∉ Ici (4*L) from not_le_of_gt hr) _

def beltFee (d N : ℕ) (L : ℝ) := price d (spreadFee N) L * ENNReal.ofReal (L^2)

lemma beltFee_fin (hd : 2 ≤ d) (N : ℕ) (L : ℝ) : beltFee d N L ≠ ⊤ :=
  ENNReal.mul_ne_top (price_finite hd (spread_fin N) L) ENNReal.ofReal_ne_top

lemma belt_step (a : GrazingBound γ ν f D) (hf : Gas H₀ f)
    (hn : ν ≤ 2) (hq : q ∈ Icc 0 (N:ℝ)) (hm : q ≤ γ+ν)
    (hL : admissibleL d L) (n : ℝ≥0∞) :
    tailCost f (capWt (power q) n) (8*L) ≤ beltFee d N L * D +
      leakage d N (spreadFee N) L * normCost f (capWt (power q) n) := by
  obtain ⟨hl,hd,hld⟩ := hL
  haveI : NeZero d := ⟨by have := hf.dim; omega⟩
  have ha := (follow_small hl).family hf.dim ν
  have hp := power_profile q
  have hk := path_dominance ha (power_weights d hq n hl) hl
    (by linarith : 8*bath d ≤ 8*L) le_rfl hld hf.meas hf.pos
    (hp.cap_meas n) (hp.band_meas n L) (residual_meas _ _)
  rw [path_integrate ha L (spread_fin N) hf.meas (hp.cap_meas n) (hp.band_meas n L)
    (residual_meas _ _),residual_total] at hk
  refine le_trans (le_mul_of_one_le_left' hf.bath_one) ?_
  rw [mul_assoc,mul_comm (slowMass f (bath d))]
  refine (mul_le_mul_of_nonneg_left hk (zero_le 2)).trans ?_
  have ht := grazing_path a hf hn hl hm hp n
  have he := hf.escape_bound (by linarith : 0 < L)
  unfold beltFee price leakage
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add ht le_rfl)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (zero_le _)) (zero_le _)))
        le_rfl) (zero_le _)) (zero_le _)).trans_eq ?_
  ring

end P23081.V3

