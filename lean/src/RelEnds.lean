import MassField
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def discarded (δ R : ℝ) : Set (Phase d) := {p | radius p < δ ∨ R < radius p}

lemma discarded_meas (δ R : ℝ) : MeasurableSet (discarded (d:=d) δ R) :=
  (measurableSet_lt radius_cont.measurable measurable_const).union
    (measurableSet_lt measurable_const radius_cont.measurable)

def edge2 (δ R : ℝ) (F : Phase d → ℝ) :=
  ∫⁻ p in discarded δ R, field2 F p

def Ends (F : ℕ → Phase d → ℝ) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ R : ℝ, 0 < δ ∧ 1 ≤ R ∧ δ ≤ R ∧ ∀ᶠ n in atTop, edge2 δ R (F n) ≤ ε

def Diffuse (u : ℕ → Vel d → ℝ) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x : Vel d,
    (∫⁻ y in Metric.closedBall x δ, field2 (u n) y) ≤ ε

lemma gas_diffuse {H₀ : ℝ} {f : ℕ → Vel d → ℝ} (hf : ∀ n, Gas H₀ (f n)) :
    Diffuse (fun n => root (f n)) := by
  haveI : NeZero d := ⟨by have := (hf 0).dim; omega⟩
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := uniform_balls (d:=d) he H₀
  refine ⟨δ,hδ,Eventually.of_forall fun n x => ?_⟩
  rw [field2_root (hf n)]; exact hh (hf n) x

variable {δ R r s : ℝ} {F G : ℕ → Phase d → ℝ}

lemma edge2_mono (F : Phase d → ℝ) (hδ : δ ≤ s) (hR : r ≤ R) :
    edge2 δ R F ≤ edge2 s r F :=
  lintegral_mono_set fun _ hp => Or.imp (fun h => lt_of_lt_of_le h hδ)
    (fun h => lt_of_le_of_lt hR h) hp

lemma edge2_swap {F : Phase d → ℝ} (hf : SqInt F) (δ R : ℝ) :
    edge2 δ R (F ∘ Prod.swap) = edge2 δ R F := by
  rw [edge2,edge2,← lintegral_indicator (discarded_meas _ _),
    ← lintegral_indicator (discarded_meas _ _)]
  have hi := ((field2_meas hf.meas).indicator (discarded_meas δ R))
  rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl,← (Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).lintegral_comp hi]
  apply lintegral_congr; intro p
  have he : radius p.swap = radius p := norm_sub_rev _ _
  simp only [indicator,discarded,mem_setOf_eq,he,field2,comp_apply]

end P23081.V3

