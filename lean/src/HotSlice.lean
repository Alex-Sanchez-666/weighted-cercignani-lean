import BroadGaussian
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def hotSlice (f : Vel d → ℝ) (R : ℝ) (g : Vel d → ℝ) :=
  tailFn R (fun v => ENNReal.ofReal (g v) * dens f v)

def burnt (f : Vel d → ℝ) (R : ℝ) (g : Vel d → ℝ) :=
  outer (hotSlice f R g) (retained f)

structure Selection (q : Kernel) (c R : ℝ) (f : Vel d → ℝ) (g : Vel d → ℝ) : Prop where
  meas : Measurable g
  unit : ∀ v, g v ∈ Icc (0:ℝ) 1
  large : ∀ (v : Vel d), R < ‖v‖ → 0 < g v → ∀ r θ : ℝ, 1 ≤ r → r ≤ 2*‖v‖ → θ ∈ front →
    16 * exp (1+c*(q r θ*g v)) * maxwell v ≤ f v

variable {f g : Vel d → ℝ} {q : Kernel} {c R : ℝ}

@[fun_prop] lemma hotSlice_meas (hf : Measurable f) (R : ℝ) (hg : Measurable g) :
    Measurable (hotSlice f R g) := tailFn_meas _ (hg.ennreal_ofReal.mul (dens_meas hf))

@[fun_prop] lemma burnt_meas (hf : Measurable f) (R : ℝ) (hg : Measurable g) :
    Measurable (burnt f R g) := outer_meas (hotSlice_meas hf R hg) (retained_meas hf)

def active (f : Vel d → ℝ) (R : ℝ) (g : Vel d → ℝ) (p : Phase d) :=
  R < ‖p.1‖ ∧ 0 < g p.1 ∧ p.2 ∈ partners f

variable {p : Phase d} {b : Kernel}

theorem inactive (h : ¬active f R g p) : burnt f R g p = 0 := by
  unfold active at h
  by_cases hx : R < ‖p.1‖
  · by_cases hg : 0 < g p.1
    · have hw : p.2 ∉ partners f := fun hw => h ⟨hx,hg,hw⟩
      simp [burnt,outer,retained,hw]
    · simp [burnt,outer,hotSlice,tailFn,hx,ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hg)]
  · simp [burnt,outer,hotSlice,tailFn,hx]

theorem active.val (h : active f R g p) :
    burnt f R g p = (ENNReal.ofReal (g p.1) * dens f p.1) * dens f p.2 := by
  simp only [burnt,outer,hotSlice,tailFn,retained,
    indicator_of_mem (show p.1 ∈ {v | R < ‖v‖} from h.1),indicator_of_mem h.2.2]

theorem active.pair (h : active f R g p) : FastSlow R (bath d) p := ⟨h.1,h.2.2.1⟩

theorem Selection.hot (h : Selection q c R f g) (hc : 0 < c) (t : Charge d b q)
    (hp : active f R g p) {r θ : ℝ} (hr : 1 ≤ r) (hx : r ≤ 2*‖p.1‖) (ht : θ ∈ front) :
    4*maxwell p.1 ≤ f p.1 ∧
    4 * exp (1+c*(q r θ*g p.1)) * (maxwell p.1*maxwell p.2) ≤ f p.1 * f p.2 := by
  have hs := h.large _ hp.1 hp.2.1 r θ hr hx ht
  have hu := t.pos (θ:=θ) (by linarith : 0 < r)
  have hv := hp.2.1
  have he : 1 ≤ exp (1+c*(q r θ*g p.1)) := Real.one_le_exp_iff.mpr (by positivity)
  have hw := hp.2.2.2
  have ha : 0 < f p.2 := by linarith [maxwell_pos p.2]
  have hm := maxwell_pos p.1
  constructor
  · nlinarith
  · have hh := mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 4 * exp (1+c*(q r θ*g p.1)) * maxwell p.1 by positivity)
    linarith [mul_le_mul_of_nonneg_right hs ha.le]

lemma active.value (h : active f R g p) (hf : ∀ v, 0 ≤ f v) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal u * burnt f R g p =
      ENNReal.ofReal ((u*g p.1)*(f p.1*f p.2)) := by
  rw [h.val,dens,dens,ENNReal.ofReal_mul (mul_nonneg hu h.2.1.le),
    ENNReal.ofReal_mul hu,ENNReal.ofReal_mul (hf _)]
  ring

end P23081.V3

