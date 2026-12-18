import PerturbLeg
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def shiftRatio (g : Vel d → ℝ) (t : ℝ) (x : Vel d) := 1+t*g x
def tiltM (p : Vel d → ℝ) (x : Vel d) := maxwell x * p x

variable {p p' : Phase d} {r θ t : ℝ} {g T : Vel d → ℝ}

lemma moves.pair (h : moves g T) (hf : Flight p p' r θ)
    (hb : ∀ v, shiftRatio g t v ∈ Icc (1/2:ℝ) 2) :
    let u := tensor2 (shiftRatio g t) (shiftRatio g t)
    4*(u p-u p')^2 ≤ unitCost r θ * (32*t^2) * (pairRate T p + pairRate T p') := by
  dsimp only [tensor2]
  have hu := leg_sq (hb p.1) (hb p'.2) (shiftRatio g t p.2) (shiftRatio g t p'.1)
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)).trans
  have he := mul_le_mul_of_nonneg_left (add_le_add (h hf) (h hf.symm_leg))
    (by positivity : 0 ≤ 32*t^2)
  simp only [Prod.fst_swap] at he
  unfold shiftRatio pairRate
  linarith only [he]

lemma moves.charged (h : moves g T) (ht : ∀ x, 0 ≤ T x)
    (hb : ∀ v, shiftRatio g t v ∈ Icc (1/2:ℝ) 2) :
    Charged (tiltM (shiftRatio g t)) (fun p => ENNReal.ofReal (32*t^2) * tollPair T p) := by
  intro p p' r θ hf
  let u := tensor2 (shiftRatio g t) (shiftRatio g t)
  have hp (q : Phase d) : 1/4 ≤ u q :=
    (by norm_num : (1:ℝ)/4 ≤ (1/2)*(1/2)).trans (mul_le_mul (hb _).1 (hb _).1
      (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/2).trans (hb _).1))
  have he (q : Phase d) : tiltM (shiftRatio g t) q.1 * tiltM (shiftRatio g t) q.2 =
      equil q * u q := mul_mul_mul_comm _ _ _ _
  dsimp only [changeLog]
  rw [he p,he p',← hf.equil_eq,← equiv_toll ht,← equiv_toll ht,← hf.equil_eq,← mul_add]
  apply (scaled_jump (equil_pos p) (hp p) (hp p')).trans
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h.pair hf hb) (equil_pos p).le)).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (equil_pos _).le (rate_pos ht _))
      (mul_nonneg (equil_pos _).le (rate_pos ht _)),← ENNReal.ofReal_mul (by positivity : 0 ≤ 32*t^2),
      ← ENNReal.ofReal_mul ((basic_charge d (fun _ _ => 0)).pos hf.pos)]
  congr 1
  ring

end P23081.V3

