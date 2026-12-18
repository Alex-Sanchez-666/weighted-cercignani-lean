import ExponentialCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g h : Vel d → ℝ} {K L J R : ℝ} {u v : Vel d} {n : ℕ}

def centerCost (K R : ℝ) (n : ℕ) := K * (1+R) + K*(1+R)^n

lemma center_norm (u v : Vel d) :
    1+‖v-u‖ ≤ (1+‖u‖)*(1+‖v‖) ∧ 1+‖v‖ ≤ (1+‖u‖)*(1+‖v-u‖) := by
  constructor
  · nlinarith [norm_sub_le v u,norm_nonneg u,norm_nonneg v]
  nlinarith [norm_le_norm_sub_add v u,norm_nonneg u,norm_nonneg (v-u)]

lemma centerCost_le (hk : 1 ≤ K) (hr : 0 ≤ R) (n : ℕ) : K ≤ centerCost K R n := by
  unfold centerCost
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by linarith)
    (le_add_of_nonneg_right hr)) (by positivity)

lemma PacketData.recenter (h : PacketData g u n K) (hu : ‖u‖ = R) :
    PacketData g 0 n (centerCost K R n) := by
  subst R
  have hk := h.scale
  have hp := zero_lt_one.trans_le hk
  refine ⟨⟨h.meas,h.pos,hk.trans (centerCost_le hk (norm_nonneg u) n),?_⟩,?_⟩
  · intro v w z hz
    have ht := (norm_nonneg _).trans hz
    rw [sub_zero]
    apply le_trans (h.shift _ _ _ hz)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left (center_norm u v).1 hp.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  intro v
  rw [sub_zero]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) (center_norm u v).2 n) (h.pos v).le)
  rw [mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.decay v) (by positivity)).trans
    (by rw [mul_comm]; exact le_add_of_nonneg_left (by positivity))

lemma FlatLoss.plus (hg : FlatLoss g J) (hh : FlatLoss h J)
    (hp : ∀ x, 0 < g x) (hq : ∀ x, 0 < h x) : FlatLoss (g+h) J := by
  intro v w z hz ht
  exact log_add_dom (hp _) (hp _) (hq _) (hq _) (hg _ _ _ hz ht) (hh _ _ _ hz ht)

end P23081.V3

