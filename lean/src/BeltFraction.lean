import AngularIntegralScale
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {G : ℝ → ℝ≥0∞} {ν t δ : ℝ}

lemma fraction_linear {a : ℝ} (ha : 0 < a) : 1 ≤ (2:ℝ)^(-a)+a := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hx := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith [add_one_le_exp (log 2 * -a)]

lemma belt_fraction {X Y W : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (hs : Y+W ≤ X)
    (hx : X ≤ ENNReal.ofReal ((2:ℝ)^a)*Y) : W ≤ ENNReal.ofReal a*X := by
  by_cases h : X = ⊤
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
    exact le_top
  let c := ENNReal.ofReal ((2:ℝ)^(-a))
  have he : c*ENNReal.ofReal ((2:ℝ)^a) = 1 := by
    unfold c
    rw [← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add (by norm_num),neg_add_cancel,Real.rpow_zero,ENNReal.ofReal_one]
  have hy : c*X ≤ Y := by
    refine (mul_le_mul_of_nonneg_left hx (zero_le c)).trans_eq ?_
    rw [← mul_assoc,he,one_mul]
  have hc : 1 ≤ c + ENNReal.ofReal a := by
    unfold c
    rw [← ENNReal.ofReal_add (by positivity) ha.le]
    exact ENNReal.one_le_ofReal.mpr (fraction_linear ha)
  apply (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (show c ≠ ⊤ from ENNReal.ofReal_ne_top) h)).mp
  refine ((add_le_add hy le_rfl).trans hs).trans ?_
  rw [← add_mul]
  exact le_mul_of_one_le_left (zero_le _) hc

lemma annular_le (hv : ∀ x, G (2*x) ≤ 4 * G x) (hn : ν < 2) (ht : 0 < t) :
    annular G ν t ≤ ENNReal.ofReal (2-ν) * cumulative G ν (2*t) := by
  refine belt_fraction (sub_pos.mpr hn) ?_ (cumulative_double hv ν t)
  unfold cumulative annular
  rw [← lintegral_union measurableSet_Ioo (show Disjoint (Ioo 0 t) (Ioo t (2*t)) from
    Set.disjoint_left.mpr (fun _ h h' => (lt_asymm h.2 h'.1)))]
  exact lintegral_mono_set (union_subset (Ioo_subset_Ioo_right (by linarith))
    (Ioo_subset_Ioo_left ht.le))

end P23081.V3

