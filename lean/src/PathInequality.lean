import TailProducts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure TailWeights (W w : ℝ → ℝ≥0∞) (J : Vel d → ℝ≥0∞) (C : ℝ≥0∞) (L R : ℝ) : Prop where
  lower : ∀ x r : ℝ, R < x → x/2 ≤ r → r ≤ 2*x → W x ≤ C * w r
  upper : ∀ x r : ℝ, R/2 < r → r/4 ≤ x → x ≤ 2*r → w r ≤ C * W x
  gauss : ∀ (v y : Vel d) (r : ℝ), R/2 < r → r/4 ≤ ‖v‖ → ‖v‖ ≤ 2*r → ‖y‖ ≤ 2*r →
    w r * mm v ≤ J v * W ‖y‖
  cutoff : ∀ r : ℝ, 0 < r → r < 4*L → w r = 0

def pathRhs (W w : ℝ → ℝ≥0∞) (J : Vel d → ℝ≥0∞) (C : ℝ≥0∞)
    (L : ℝ) (f : Vel d → ℝ) (z : Event d) :=
  C*4 * (w (radius z.1) * deltaSq (fluctPair f) z +
    outer J (weighted f W) z.1 + C * outCost f W L z.2 + outer J (weighted f W) z.2)

variable {f : Vel d → ℝ} {W w : ℝ → ℝ≥0∞} {J : Vel d → ℝ≥0∞} {C : ℝ≥0∞} {L R D : ℝ}

@[fun_prop] theorem pathRhs_meas (hW : Measurable W) (hw : Measurable w)
    (hJ : Measurable J) (hf : Measurable f) (C : ℝ≥0∞) (L : ℝ) :
    Measurable (pathRhs W w J C L f) := by unfold pathRhs; fun_prop

lemma outside_zero {p : Phase d} (hn : ¬ FastSlow R D p) :
    inCost f W R D p = 0 := by
  unfold FastSlow at hn
  by_cases hx : R < ‖p.1‖
  · have hy : ¬‖p.2‖ ≤ D := fun h => hn ⟨hx,h⟩
    simp [inCost,outer,coreFn,hy]
  · simp [inCost,outer,tailFn,hx]

lemma TailWeights.gaussian (h : TailWeights W w J C L R)
    {p : Phase d} {r : ℝ} (hr : R/2 < r) (h₁ : r/4 ≤ ‖p.1‖)
    (h₂ : ‖p.1‖ ≤ 2*r) (h₃ : ‖p.2‖ ≤ 2*r) :
    w r * (mm p.1 * devSq f p.2) ≤ outer J (weighted f W) p := by
  rw [← mul_assoc,outer,weighted,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.gauss p.1 p.2 r hr h₁ h₂ h₃) (zero_le _)

lemma TailWeights.fast_pair (h : TailWeights W w J C L R) (hL : 1 ≤ L)
    (hD : 8*D ≤ R) (hR : 8*L ≤ R) (hLD : 2*π*D ≤ L) (hf : ∀ v, 0 ≤ f v)
    {v : Vel d} {r : Radius} {k σ : Dir d}
    (hp : FastSlow R D (state v r.val k))
    (ht : arc (k,σ) ∈ Icc (L/r.val) (π/2)) :
    inCost f W R D (state v r.val k) ≤
      pathRhs W w J C L f (state v r.val k,state v r.val σ) := by
  obtain ⟨_,hd,hx,hy⟩ := far_state hD hR r hp
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := fast_bounds hD hR hLD r hp ht
  set p := state v r.val k
  set q := state v r.val σ
  have hr : R/2 < r.val := by linarith [hp.1]
  have hz : L / (4*π) < ‖q.2‖ := by
    refine lt_of_lt_of_le ?_ h₃
    exact div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith [pi_pos])
  have ha := h.gaussian (f:=f) (p:=p) hr (by linarith) (by linarith) (by linarith [hp.2])
  have hb := h.gaussian (f:=f) (p:=q) hr h₁ h₂ h₄
  have he : w r.val * (devSq f q.1 * dens f q.2) ≤ C * outCost f W L q := by
    rw [outCost,outer,tailFn,indicator_of_mem (show q.2 ∈ {x | L/(4*π) < ‖x‖} from hz),
      weighted,← mul_assoc C,← mul_assoc C,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h.upper _ _ hr h₁ h₂) (zero_le _)) (zero_le _)
  have hi : inCost f W R D p = W ‖p.1‖ * (devSq f p.1 * dens f p.2) := by
    rw [inCost,outer,tailFn,coreFn,indicator_of_mem (show p.1 ∈ {x | R < ‖x‖} from hp.1),
      indicator_of_mem (show p.2 ∈ {x | ‖x‖ ≤ D} from hp.2),weighted,mul_assoc]
  rw [hi]
  refine (mul_le_mul (h.lower _ _ hp.1 hx hy) (path_pointwise hf p q) (zero_le _) (zero_le _)).trans ?_
  rw [mul_mul_mul_comm]
  have hpr : radius p = r.val := radius_state _ _ _
  simp only [pathRhs,hpr]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add le_rfl ha) he) hb

end P23081.V3

