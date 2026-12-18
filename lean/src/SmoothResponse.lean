import SmoothToll
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped ContDiff NNReal
variable {g : Vel d → ℝ}

theorem smooth_moves (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ K : ℝ, 0 ≤ K ∧ moves g (fun _ => K) := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  obtain ⟨H,hh⟩ := hc.exists_bound_of_continuous hs.continuous
  simp only [Real.norm_eq_abs] at hh
  let K := (L:ℝ)^2 + (2*H)^2
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro p p' r θ hf
  have hr := mul_pos hf.pos hf.ang.1
  have he (u : Phase d) : K ≤ legRate (fun _ => K) u :=
    le_mul_of_one_le_right hk (one_le_pow₀ (by simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((he p).trans
    (le_add_of_nonneg_right (hk.trans (he p')))) (by unfold unitCost; positivity))
  rw [unitCost,← mul_pow]
  rcases le_total (r*θ) 1 with h|h
  · rw [min_eq_right (by nlinarith : (r*θ)^2 ≤ 1)]
    have ht := hl.dist_le_mul p.1 p'.1
    rw [Real.dist_eq,dist_eq_norm] at ht
    have hu := pow_le_pow_left₀ (abs_nonneg _)
      (ht.trans (mul_le_mul_of_nonneg_left hf.left L.coe_nonneg)) 2
    rw [sq_abs,mul_pow (L:ℝ),mul_comm] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  rw [min_eq_left (by nlinarith : 1 ≤ (r*θ)^2),one_mul]
  have ht := (abs_sub (g p.1) (g p'.1)).trans (add_le_add (hh _) (hh _))
  have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,← two_mul] at hu
  exact hu.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem Angular.smooth_upper {b : ℝ → ℝ} {γ : ℝ} (h : Angular d b)
    (hg : -(d:ℝ) < γ) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (∀ v, shiftRatio g t v ∈ Icc (1/2:ℝ) 2) →
      diss (product γ b) (tiltM (shiftRatio g t)) ≤ ENNReal.ofReal (C*t^2) := by
  obtain ⟨K,hk,hm⟩ := smooth_moves hs hc
  obtain ⟨D,hd,hu⟩ := h.perturb_upper hg
  let P := rawA d (fun _ => b) γ
  let k := D * totalToll (d:=d) P (fun _ => K)
  have hf : k ≠ ⊤ := ENNReal.mul_ne_top hd ((h.profiles γ).1.const_toll d hk)
  refine ⟨k.toReal,ENNReal.toReal_nonneg,?_⟩
  intro t hb
  apply (hu hs.continuous.measurable measurable_const (fun _ => hk) hm hb).trans_eq
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hf,mul_right_comm]

end P23081.V3

