import SignedTransfer
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}


variable {f : Vel d → ℝ} {W w : ℝ → ℝ≥0∞} {J : Vel d → ℝ≥0∞}
  {C : ℝ≥0∞} {L R D : ℝ} {b : Kernel}

theorem lin_dominance (a : AngularFamily d b) (h : TailWeights W w J C L R)
    (hL : 1 ≤ L) (hD : 8*D ≤ R) (hR : 8*L ≤ R) (hLD : 2*π*D ≤ L)
    (hf : Measurable f)
    (hW : Measurable W) (hw : Measurable w) (hJ : Measurable J) :
    farCost f W R * slowMass (maxwell (d:=d)) D ≤ ∫⁻ z, linRhs W w J C L f z ∂pathEvents d b L := by
  rw [← linIn_int hf hW,← a.incoming L (linIn_meas hf hW R D)]
  refine pathEvents_mono a.meas L (by fun_prop) (linRhs_meas hW hw hJ hf C L) ?_
  intro v r k
  by_cases he : FastSlow R D (state v r.val k)
  · filter_upwards [advance_support (a.each _ r.property).meas hL
      (far_state hD hR r he).1 k] with σ hσ
    exact h.lin_fast hL hD hR hLD he hσ
  · filter_upwards with σ
    simp only [lin_outside_zero he,zero_le]

theorem lin_integrate (a : AngularFamily d b) (L : ℝ) (hC : C ≠ ⊤)
    (hf : Measurable f) (hW : Measurable W) (_hw : Measurable w) (hJ : Measurable J) :
    (∫⁻ z, linRhs W w J C L f z ∂pathEvents d b L) =
    C*4 * ((∫⁻ z, w (radius z.1) * deltaSq (changePair f) z ∂pathEvents d b L) +
      (∫⁻ v, J v) * fullCost f W + C * (fullCost f W * escaped (maxwell (d:=d)) L) +
      (∫⁻ v, J v) * fullCost f W) := by
  have ht := outer_meas hJ (sqWeighted_meas hf hW)
  unfold linRhs
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_right _ (by fun_prop),
      lintegral_add_right _ (by fun_prop),lintegral_add_right _ (by fun_prop),
      lintegral_const_mul' _ _ hC, a.incoming L ht,a.outgoing L ht,
      a.outgoing L (linOut_meas hf hW L),outer_int hJ (sqWeighted_meas hf hW),linOut_int hf hW]
  rfl

theorem lin_tail (a : AngularFamily d b) (γ : ℝ)
    (h : TailWeights W w J C L R) (hC : C ≠ ⊤)
    (hL : 1 ≤ L) (hD : 8*D ≤ R) (hR : 8*L ≤ R) (hLD : 2*π*D ≤ L)
    (hf : Measurable f)
    (hW : Measurable W) (hw : Measurable w) (hJ : Measurable J)
    (hg : ∀ r, 0 < r → w r ≤ ENNReal.ofReal (rawA d b γ r)) :
    farCost f W R * slowMass (maxwell (d:=d)) D ≤
      (C*4 * pathPrice d L) * dirForm (coupled γ b) (changePair f) +
        (C*4 * (2*(∫⁻ v, J v) + C * escaped (maxwell (d:=d)) L)) * fullCost f W := by
  refine (lin_dominance a h hL hD hR hLD hf hW hw hJ).trans ?_
  rw [lin_integrate a L hC hf hW hw hJ]
  have hd := a.path_control γ hL hw h.cutoff hg (changePair_meas hf)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hd le_rfl) le_rfl)
    le_rfl) (zero_le _)).trans_eq (by ring)


end P23081.V3

