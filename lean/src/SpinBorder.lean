import PairEnds
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F G : Phase d → ℝ} {δ R γ : ℝ}

def kinetic (γ r : ℝ) := ENNReal.ofReal (r^γ)

lemma kinetic_lower (γ : ℝ) (hδ : 0 < δ) (hR : 1 ≤ R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, δ ≤ r → r ≤ R → 1 ≤ C * kinetic γ r := by
  let m := min (δ^γ) (R^γ)
  have hR' : 0 < R := by linarith
  have hm : 0 < m := by unfold m; positivity
  refine ⟨(ENNReal.ofReal m)⁻¹,ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne',?_⟩
  intro r hr hs
  rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply ENNReal.ofReal_le_ofReal
  rcases le_total 0 γ with ht|ht
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow hδ.le hr ht)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hδ.trans_le hr) hs ht)

lemma radius_collide (Q : Iso d) (p : Phase d) : radius (collide Q p) = radius p := by
  have he := congrArg Prod.snd (cm_assemble ((cm p).1,Q (cm p).2))
  change (collide Q p).1 - (collide Q p).2 = Q (p.1-p.2) at he
  rw [radius,he,LinearIsometryEquiv.norm_map]; rfl

def border (δ R : ℝ) (F G : Phase d → ℝ) (p : Phase d) :=
  (discarded δ R).indicator (field2 F) p + field2 (G-F) p

lemma border_meas (hf : Measurable F) (hg : Measurable G) (δ R : ℝ) :
    Measurable (border δ R F G) :=
  ((field2_meas hf).indicator (discarded_meas _ _)).add (field2_meas (hg.sub hf))

lemma border_int (hf : Measurable F) (G : Phase d → ℝ) (δ R : ℝ) :
    (∫⁻ p, border δ R F G p) = edge2 δ R F + sqCost (G-F) := by
  unfold border
  rw [lintegral_add_left ((field2_meas hf).indicator (discarded_meas _ _)),
    lintegral_indicator (discarded_meas _ _)]
  rfl

lemma delta_bound (F G : Phase d → ℝ) (p q : Phase d) :
    deltaSq F (p,q) ≤ 4 * (deltaSq G (p,q) + (field2 (G-F) q + field2 (G-F) p)) := by
  simp only [deltaSq,field2,Pi.sub_apply]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (G q-G p - (F q-F p)/2),sq_nonneg ((G q-F q)+(G p-F p)),
    sq_nonneg ((G q-F q)-(G p-F p))]

lemma edge_bound (F : Phase d → ℝ) (p q : Phase d) :
    deltaSq F (p,q) ≤ 4 * (field2 F q + field2 F p) := by
  simp only [deltaSq,field2]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (F q+F p)]

end P23081.V3

