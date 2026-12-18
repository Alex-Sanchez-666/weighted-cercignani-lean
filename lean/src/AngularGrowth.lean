import Localization
open MeasureTheory Set Real Filter Topology
namespace P23081

noncomputable def angularCap (K : Kernel) (a t : ℝ) :=
  min 1 ((a*t)^2) * |folded K.b t|

def AngularGrowth (K : Kernel) (ν : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a →
    IntegrableOn (angularCap K a) (Ioc 0 (π/2)) ∧
    (∫ t in Ioc 0 (π/2), angularCap K a t) ≤ C * a^ν

theorem angularCap_meas (K : Kernel) (a : ℝ) : Measurable (angularCap K a) := by
  have hm := K.meas
  unfold angularCap folded
  fun_prop

theorem capNonneg (K : Kernel) (a t : ℝ) : 0 ≤ angularCap K a t := by
  unfold angularCap; positivity

theorem cutoffGrowth (K : Kernel) (h : IntegrableOn (folded K.b) (Ioc 0 (π/2))) :
    AngularGrowth K 0 := by
  let I := ∫ t in Ioc 0 (π/2), |folded K.b t|
  have hi : 0 ≤ I := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨1+I,by linarith,?_⟩
  intro a _
  have hu (t : ℝ) : angularCap K a t ≤ |folded K.b t| :=
    mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)
  have hj : IntegrableOn (angularCap K a) (Ioc 0 (π/2)) := by
    apply h.abs.mono' (angularCap_meas K a).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (capNonneg K a t)]
    exact hu t
  refine ⟨hj,(integral_mono hj h.abs hu).trans ?_⟩
  rw [rpow_zero,mul_one]
  exact le_add_of_nonneg_left zero_le_one

theorem grazingGrowth (K : Kernel) {ν B : ℝ} (hν : 0 < ν) (h₂ : ν < 2) (hb : 0 < B)
    (h : ∀ t ∈ Ioc (0:ℝ) (π/2), folded K.b t ≤ B*t^(-1-ν)) : AngularGrowth K ν := by
  let I := ∫ t in Ioi 0, envelope ν 1 t
  have hi : 0 ≤ I := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using envNonneg ht _ _
  refine ⟨1+B*I,by positivity,?_⟩
  intro a ha
  obtain ⟨hj,he⟩ := envScale hν h₂ ha
  have hsub : Ioc (0:ℝ) (π/2) ⊆ Ioi 0 := fun _ ht => ht.1
  have hm : IntegrableOn (fun t => B*envelope ν a t) (Ioc 0 (π/2)) := (hj.mono_set hsub).const_mul _
  have hle : ∀ᵐ t ∂volume.restrict (Ioc 0 (π/2)), angularCap K a t ≤ B*envelope ν a t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold angularCap envelope
    rw [abs_of_nonneg (folded_pos K ht),mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (h t ht) (by positivity)
  have hh : IntegrableOn (angularCap K a) (Ioc 0 (π/2)) := by
    apply hm.mono' (angularCap_meas K a).aestronglyMeasurable
    filter_upwards [hle] with t ht
    rwa [Real.norm_eq_abs,abs_of_nonneg (capNonneg K a t)]
  refine ⟨hh,(integral_mono_ae hh hm hle).trans ?_⟩
  rw [integral_const_mul]
  have hu : (∫ t in Ioc 0 (π/2), envelope ν a t) ≤ ∫ t in Ioi 0, envelope ν a t := by
    apply setIntegral_mono_set hj _ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using envNonneg ht _ _
  rw [he] at hu
  unfold I
  linarith [mul_le_mul_of_nonneg_left hu hb.le,rpow_nonneg ha ν]
end P23081
