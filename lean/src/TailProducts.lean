import WeightedDeviation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def tailFn (R : ℝ) (g : Vel d → ℝ≥0∞) := {v : Vel d | R < ‖v‖}.indicator g
def coreFn (R : ℝ) (g : Vel d → ℝ≥0∞) := {v : Vel d | ‖v‖ ≤ R}.indicator g

theorem tailMeasSet (R : ℝ) : MeasurableSet {v : Vel d | R < ‖v‖} :=
  measurableSet_lt measurable_const measurable_norm
theorem coreMeasSet (R : ℝ) : MeasurableSet {v : Vel d | ‖v‖ ≤ R} :=
  measurableSet_le measurable_norm measurable_const
variable {g h : Vel d → ℝ≥0∞} {f : Vel d → ℝ} {W : ℝ → ℝ≥0∞}

@[fun_prop] lemma tailFn_meas (R : ℝ) (hg : Measurable g) : Measurable (tailFn R g) :=
  hg.indicator (tailMeasSet R)
@[fun_prop] lemma coreFn_meas (R : ℝ) (hg : Measurable g) : Measurable (coreFn R g) :=
  hg.indicator (coreMeasSet R)

def outer (g h : Vel d → ℝ≥0∞) (p : Phase d) := g p.1 * h p.2
@[fun_prop] lemma outer_meas (hg : Measurable g) (hh : Measurable h) :
    Measurable (outer g h) := (hg.comp measurable_fst).mul (hh.comp measurable_snd)
theorem outer_int (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ p, outer g h p) = (∫⁻ v, g v) * ∫⁻ w, h w :=
  lintegral_prod_mul hg.aemeasurable hh.aemeasurable

theorem normCost_tails (R : ℝ) (W : ℝ → ℝ≥0∞) (f : Vel d → ℝ) :
    normCost f W = (∫⁻ v, coreFn R (weighted f W) v) + tailCost f W R := by
  rw [coreFn,lintegral_indicator (coreMeasSet R),normCost,
    ← lintegral_add_compl _ (coreMeasSet R)]
  simp only [tailCost,compl_setOf,not_le]

def slowMass (f : Vel d → ℝ) (D : ℝ) := ∫⁻ w, coreFn D (dens f) w
def escaped (f : Vel d → ℝ) (L : ℝ) := ∫⁻ w, tailFn (L/(4*π)) (dens f) w

def inCost (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (R D : ℝ) :=
  outer (tailFn R (weighted f W)) (coreFn D (dens f))

def outCost (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (L : ℝ) :=
  outer (weighted f W) (tailFn (L/(4*π)) (dens f))

@[fun_prop] lemma inCost_meas (hf : Measurable f) (hW : Measurable W) (R D : ℝ) :
    Measurable (inCost f W R D) := by unfold inCost; fun_prop
@[fun_prop] lemma outCost_meas (hf : Measurable f) (hW : Measurable W) (L : ℝ) :
    Measurable (outCost f W L) := by unfold outCost; fun_prop

theorem inCost_int (hf : Measurable f) (hW : Measurable W) (R D : ℝ) :
    (∫⁻ p, inCost f W R D p) = tailCost f W R * slowMass f D := by
  rw [inCost,outer_int (by fun_prop) (by fun_prop),tailFn,lintegral_indicator (tailMeasSet R)]
  rfl

theorem outCost_int (hf : Measurable f) (hW : Measurable W) (L : ℝ) :
    (∫⁻ p, outCost f W L p) = normCost f W * escaped f L :=
  outer_int (by fun_prop) (by fun_prop)

end P23081.V3

