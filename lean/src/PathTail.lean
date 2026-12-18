import PathInequality
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ} {W w : ℝ → ℝ≥0∞} {J : Vel d → ℝ≥0∞}
  {C : ℝ≥0∞} {L R D : ℝ} {b : Kernel}

theorem path_dominance (a : AngularFamily d b) (h : TailWeights W w J C L R)
    (hL : 1 ≤ L) (hD : 8*D ≤ R) (hR : 8*L ≤ R) (hLD : 2*π*D ≤ L)
    (hf : Measurable f) (hp : ∀ v, 0 ≤ f v)
    (hW : Measurable W) (hw : Measurable w) (hJ : Measurable J) :
    tailCost f W R * slowMass f D ≤ ∫⁻ z, pathRhs W w J C L f z ∂pathEvents d b L := by
  rw [← inCost_int hf hW,← a.incoming L (inCost_meas hf hW R D)]
  refine pathEvents_mono a.meas L (by fun_prop) (pathRhs_meas hW hw hJ hf C L) ?_
  intro v r k
  by_cases he : FastSlow R D (state v r.val k)
  · filter_upwards [advance_support (a.each _ r.property).meas hL
      (far_state hD hR r he).1 k] with σ hσ
    exact h.fast_pair hL hD hR hLD hp he hσ
  · filter_upwards with σ
    simp only [outside_zero he,zero_le]

theorem path_integrate (a : AngularFamily d b) (L : ℝ) (hC : C ≠ ⊤)
    (hf : Measurable f) (hW : Measurable W) (_hw : Measurable w) (hJ : Measurable J) :
    (∫⁻ z, pathRhs W w J C L f z ∂pathEvents d b L) =
    C*4 * ((∫⁻ z, w (radius z.1) * deltaSq (fluctPair f) z ∂pathEvents d b L) +
      (∫⁻ v, J v) * normCost f W + C * (normCost f W * escaped f L) +
      (∫⁻ v, J v) * normCost f W) := by
  have ht := outer_meas hJ (weighted_meas hf hW)
  unfold pathRhs
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_right _ (by fun_prop),
      lintegral_add_right _ (by fun_prop),lintegral_add_right _ (by fun_prop),
      lintegral_const_mul' _ _ hC, a.incoming L ht,a.outgoing L ht,
      a.outgoing L (outCost_meas hf hW L),outer_int hJ (weighted_meas hf hW),outCost_int hf hW]
  rfl

theorem path_tail (a : AngularFamily d b) (γ : ℝ)
    (h : TailWeights W w J C L R) (hC : C ≠ ⊤)
    (hL : 1 ≤ L) (hD : 8*D ≤ R) (hR : 8*L ≤ R) (hLD : 2*π*D ≤ L)
    (hf : Measurable f) (hp : ∀ v, 0 ≤ f v)
    (hW : Measurable W) (hw : Measurable w) (hJ : Measurable J)
    (hg : ∀ r, 0 < r → w r ≤ ENNReal.ofReal (rawA d b γ r)) :
    tailCost f W R * slowMass f D ≤
      (C*4 * pathPrice d L) * diss (coupled γ b) f +
        (C*4 * (2*(∫⁻ v, J v) + C * escaped f L)) * normCost f W := by
  refine (path_dominance a h hL hD hR hLD hf hp hW hw hJ).trans ?_
  rw [path_integrate a L hC hf hW hw hJ]
  have hd := (a.path_control γ hL hw h.cutoff hg (fluctPair_meas hf)).trans
    (mul_le_mul_of_nonneg_left (fluct_le _ hp) (zero_le _))
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hd le_rfl) le_rfl)
    le_rfl) (zero_le _)).trans_eq (by ring)

end P23081.V3

