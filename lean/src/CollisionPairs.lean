import WeakCollision
open MeasureTheory Real Set Filter
namespace P23081
abbrev PairState := (R3 × R3) × (R3 × R3)
noncomputable def pairMap (z : Phase) : PairState :=
  (z.1,z.1.1+jump z,z.1.2-jump z)
noncomputable def hardWeight (z : Phase) := ‖z.1.1-z.1.2‖ * (sin z.2.1/2)
noncomputable def pairLaw := (densityLaw base hardWeight).map pairMap
def exchange (p : PairState) := p.swap
def relabel (p : PairState) := (p.1.swap,p.2.swap)
structure CollisionSymmetry : Prop where
  time : MeasurePreserving exchange pairLaw pairLaw
  labels : MeasurePreserving relabel pairLaw pairLaw

theorem pairMapMeas : Measurable pairMap := by
  have := jump_meas
  unfold pairMap
  fun_prop
theorem hardWeightMeas : Measurable hardWeight := by unfold hardWeight; fun_prop
theorem hardWeightNonneg : ∀ᵐ z ∂base, 0 ≤ hardWeight z := by
  have hh : ∀ᵐ z ∂base, 0 ≤ sin z.2.1 := Measure.quasiMeasurePreserving_snd.ae angleSinNonneg
  exact hh.mono fun z hz => mul_nonneg (norm_nonneg _) (div_nonneg hz (by norm_num))

theorem pairIntegral {F : PairState → ℝ} (hm : Measurable F) :
    (∫ p, F p ∂pairLaw) = ∫ z, hardWeight z*F (pairMap z) ∂base := by
  rw [pairLaw,integral_map pairMapMeas.aemeasurable hm.aestronglyMeasurable,densityLaw,
    integral_withDensity_eq_integral_toReal_smul hardWeightMeas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hardWeightNonneg] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

theorem pairIntegrable {F : PairState → ℝ} (hm : Measurable F) :
    Integrable F pairLaw ↔ Integrable (fun z => hardWeight z*F (pairMap z)) base := by
  rw [pairLaw,integrable_map_measure hm.aestronglyMeasurable pairMapMeas.aemeasurable,densityLaw,
    integrable_withDensity_iff_integrable_smul' hardWeightMeas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hardWeightNonneg] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]
  rfl

noncomputable def pairTest (g φ : R3 → ℝ) (p : PairState) :=
  φ p.1.1*(g p.2.1*g p.2.2-g p.1.1*g p.1.2)

theorem pairTestMeas {g φ : R3 → ℝ} (hg : Measurable g) (hφ : Measurable φ) :
    Measurable (pairTest g φ) := by unfold pairTest; fun_prop

theorem pullTest (g φ : R3 → ℝ) (z : Phase) :
    hardWeight z*pairTest g φ (pairMap z) = weakTerm g φ z := by
  exact mul_left_comm _ _ _
end P23081
