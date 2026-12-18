import SignedField
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {f : Vel d → ℝ} {W : ℝ → ℝ≥0∞}

def linIn (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (R D : ℝ) :=
  outer (tailFn R (sqWeighted f W)) (coreFn D (mm))

def linOut (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (L : ℝ) :=
  outer (sqWeighted f W) (tailFn (L/(4*π)) (mm))

@[fun_prop] lemma linIn_meas (hf : Measurable f) (hW : Measurable W) (R D : ℝ) :
    Measurable (linIn f W R D) := by unfold linIn; fun_prop
@[fun_prop] lemma linOut_meas (hf : Measurable f) (hW : Measurable W) (L : ℝ) :
    Measurable (linOut f W L) := by unfold linOut; fun_prop

theorem linIn_int (hf : Measurable f) (hW : Measurable W) (R D : ℝ) :
    (∫⁻ p, linIn f W R D p) = farCost f W R * slowMass (maxwell (d:=d)) D := by
  rw [linIn,outer_int (by fun_prop) (by fun_prop)]
  rfl

theorem linOut_int (hf : Measurable f) (hW : Measurable W) (L : ℝ) :
    (∫⁻ p, linOut f W L p) = fullCost f W * escaped (maxwell (d:=d)) L :=
  outer_int (by fun_prop) (by fun_prop)

def linRhs (W w : ℝ → ℝ≥0∞) (J : Vel d → ℝ≥0∞) (C : ℝ≥0∞)
    (L : ℝ) (f : Vel d → ℝ) (z : Event d) :=
  C*4 * (w (radius z.1) * deltaSq (changePair f) z +
    outer J (sqWeighted f W) z.1 + C * linOut f W L z.2 + outer J (sqWeighted f W) z.2)

variable {f : Vel d → ℝ} {W w : ℝ → ℝ≥0∞} {J : Vel d → ℝ≥0∞} {C : ℝ≥0∞} {L R D : ℝ}

@[fun_prop] theorem linRhs_meas (hW : Measurable W) (hw : Measurable w)
    (hJ : Measurable J) (hf : Measurable f) (C : ℝ≥0∞) (L : ℝ) :
    Measurable (linRhs W w J C L f) := by unfold linRhs; fun_prop

lemma lin_outside_zero {p : Phase d} (hn : ¬ FastSlow R D p) :
    linIn f W R D p = 0 := by
  unfold FastSlow at hn
  by_cases hx : R < ‖p.1‖
  · have hy : ¬‖p.2‖ ≤ D := fun h => hn ⟨hx,h⟩
    simp [linIn,outer,coreFn,hy]
  · simp [linIn,outer,tailFn,hx]

lemma TailWeights.lin_gaussian (h : TailWeights W w J C L R)
    {p : Phase d} {r : ℝ} (hr : R/2 < r) (h₁ : r/4 ≤ ‖p.1‖)
    (h₂ : ‖p.1‖ ≤ 2*r) (h₃ : ‖p.2‖ ≤ 2*r) :
    w r * (mm p.1 * field2 f p.2) ≤ outer J (sqWeighted f W) p := by
  rw [← mul_assoc,outer,sqWeighted,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.gauss p.1 p.2 r hr h₁ h₂ h₃) (zero_le _)

lemma TailWeights.lin_fast (h : TailWeights W w J C L R) (hL : 1 ≤ L)
    (hD : 8*D ≤ R) (hR : 8*L ≤ R) (hLD : 2*π*D ≤ L)
    {v : Vel d} {r : Radius} {k σ : Dir d}
    (hp : FastSlow R D (state v r.val k))
    (ht : arc (k,σ) ∈ Icc (L/r.val) (π/2)) :
    linIn f W R D (state v r.val k) ≤
      linRhs W w J C L f (state v r.val k,state v r.val σ) := by
  obtain ⟨_,hd,hx,hy⟩ := far_state hD hR r hp
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := fast_bounds hD hR hLD r hp ht
  set p := state v r.val k
  set q := state v r.val σ
  have hr : R/2 < r.val := by linarith [hp.1]
  have hz : L / (4*π) < ‖q.2‖ := by
    refine lt_of_lt_of_le ?_ h₃
    exact div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith [pi_pos])
  have ha := h.lin_gaussian (f:=f) (p:=p) hr (by linarith) (by linarith) (by linarith [hp.2])
  have hb := h.lin_gaussian (f:=f) (p:=q) hr h₁ h₂ h₄
  have he : w r.val * (field2 f q.1 * mm q.2) ≤ C * linOut f W L q := by
    rw [linOut,outer,tailFn,indicator_of_mem (show q.2 ∈ {x | L/(4*π) < ‖x‖} from hz),
      sqWeighted,← mul_assoc C,← mul_assoc C,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h.upper _ _ hr h₁ h₂) (zero_le _)) (zero_le _)
  have hi : linIn f W R D p = W ‖p.1‖ * (field2 f p.1 * mm p.2) := by
    rw [linIn,outer,tailFn,coreFn,indicator_of_mem (show p.1 ∈ {x | R < ‖x‖} from hp.1),
      indicator_of_mem (show p.2 ∈ {x | ‖x‖ ≤ D} from hp.2),sqWeighted,mul_assoc]
  rw [hi]
  refine (mul_le_mul (h.lower _ _ hp.1 hx hy) (linear_path_point f p q) (zero_le _) (zero_le _)).trans ?_
  rw [mul_mul_mul_comm]
  have hpr : radius p = r.val := radius_state _ _ _
  simp only [linRhs,hpr]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add le_rfl ha) he) hb


end P23081.V3

