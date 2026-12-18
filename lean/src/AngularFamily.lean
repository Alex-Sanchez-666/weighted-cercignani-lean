import ScatteringMeasure
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure AngularFamily (d : ℕ) (b : Kernel) : Prop where
  meas : Measurable (uncurry b)
  each : ∀ r, 0 < r → Angular d (b r)

def coupled (γ : ℝ) (b : Kernel) : Kernel := fun r θ => product γ (b r) r θ
def rawA (d : ℕ) (b : Kernel) (γ r : ℝ) := r^γ * H (beta d (b r)) r
def rawK (d : ℕ) (b : Kernel) (γ r : ℝ) := r^γ * J (beta d (b r)) r

variable {b : Kernel} {F : Event d → ℝ≥0∞} {G : Phase d → ℝ≥0∞}

theorem AngularFamily.dim (h : AngularFamily d b) : 2 ≤ d :=
  (h.each 1 zero_lt_one).dim

theorem Angular.family {g : ℝ → ℝ} (h : Angular d g) :
    AngularFamily d (fun _ => g) :=
  ⟨h.meas.comp measurable_snd,fun _ _ => h⟩

theorem AngularFamily.coupled_meas (h : AngularFamily d b) (γ : ℝ) :
    Measurable (uncurry (coupled γ b)) := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1 ^ γ) := by fun_prop
  exact Measurable.ite (measurable_snd measurableSet_Iic) (hm.mul h.meas) measurable_const

theorem AngularFamily.incoming (h : AngularFamily d b) (L : ℝ) (hG : Measurable G) :
    (∫⁻ z, G z.1 ∂pathEvents d b L) = ∫⁻ p, G p := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  rw [pathEvents_int h.meas L (by fun_prop),phase_lintegral hG]
  refine lintegral_congr fun v => lintegral_congr fun r => lintegral_congr fun k => ?_
  haveI := (h.each _ r.property).advance_prob r.property L k
  simp only [lintegral_const,measure_univ,mul_one]

theorem AngularFamily.reversal (h : AngularFamily d b) (L : ℝ) (hF : Measurable F) :
    (∫⁻ z, F z.swap ∂pathEvents d b L) = ∫⁻ z, F z ∂pathEvents d b L := by
  rw [pathEvents_int h.meas L (by fun_prop),pathEvents_int h.meas L hF]
  refine lintegral_congr fun v => lintegral_congr fun r => ?_
  exact (h.each _ r.property).symmetric L r.val
    (F:=fun p => F (state v r.val p.1,state v r.val p.2)) (by fun_prop)

theorem AngularFamily.outgoing (h : AngularFamily d b) (L : ℝ) (hG : Measurable G) :
    (∫⁻ z, G z.2 ∂pathEvents d b L) = ∫⁻ p, G p :=
  (h.reversal L (F:=fun z => G z.1) (by fun_prop)).trans (h.incoming L hG)

theorem AngularFamily.marginals (h : AngularFamily d b) (L : ℝ) :
    MeasurePreserving Prod.fst (pathEvents d b L) volume ∧
    MeasurePreserving Prod.snd (pathEvents d b L) volume := by
  constructor
  · refine ⟨measurable_fst,?_⟩
    ext s hs
    have hh := h.incoming L (G:=s.indicator (fun _ => 1)) (measurable_const.indicator hs)
    rw [← setLIntegral_one,← lintegral_indicator hs, lintegral_map (measurable_const.indicator hs) measurable_fst]
    rw [lintegral_indicator hs,setLIntegral_one] at hh
    exact hh
  · refine ⟨measurable_snd,?_⟩
    ext s hs
    have hh := h.outgoing L (G:=s.indicator (fun _ => 1)) (measurable_const.indicator hs)
    rw [← setLIntegral_one,← lintegral_indicator hs,lintegral_map (measurable_const.indicator hs) measurable_snd]
    rw [lintegral_indicator hs,setLIntegral_one] at hh
    exact hh

end P23081.V3

