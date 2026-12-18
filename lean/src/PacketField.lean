import TangentUpper
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def spread (u p : Phase d) := 1 + ‖p.1 - u.1‖ + ‖p.2 - u.2‖

lemma spread_one (u p : Phase d) : 1 ≤ spread u p := by
  unfold spread; linarith [norm_nonneg (p.1-u.1),norm_nonneg (p.2-u.2)]

lemma spread_pos (u p : Phase d) : 0 < spread u p := zero_lt_one.trans_le (spread_one _ _)

lemma radius_shift (p u : Phase d) : radius p ≤ radius u + spread u p - 1 := by
  have he : p.1-p.2 = (u.1-u.2) + ((p.1-u.1) - (p.2-u.2)) := by abel
  rw [radius,he]
  refine (norm_add_le _ _).trans ?_
  unfold radius spread
  linarith [norm_sub_le (p.1-u.1) (p.2-u.2)]

lemma radius_back (p u : Phase d) : radius u ≤ radius p + spread u p - 1 := by
  have h := radius_shift u p
  simpa only [spread,norm_sub_rev u.1 p.1,norm_sub_rev u.2 p.2] using h

lemma spread_product (u p : Phase d) :
    spread u p ≤ (1+‖p.1-u.1‖)*(1+‖p.2-u.2‖) := by
  unfold spread; nlinarith [mul_nonneg (norm_nonneg (p.1-u.1)) (norm_nonneg (p.2-u.2))]

structure Packet (g : Vel d → ℝ) (u : Vel d) (K : ℝ) : Prop where
  meas : Measurable g
  pos : ∀ v, 0 < g v
  scale : 1 ≤ K
  shift : ∀ (v w : Vel d) (z : ℝ), ‖v-w‖ ≤ z →
    log (g v / g w) ≤ K * (1+‖v-u‖) * (z+z^2)

def FlatLoss (g : Vel d → ℝ) (K : ℝ) :=
  ∀ (v w : Vel d) (z : ℝ), ‖v-w‖ ≤ z → 1 ≤ z →
    log (g v / g w) ≤ K * log (1+z^2)

variable {g h : Vel d → ℝ} {K L : ℝ} {u v : Vel d}

lemma pair_log {p p' : Phase d} (hg : ∀ x, 0 < g x) (hh : ∀ x, 0 < h x) :
    log (tensor2 g h p / tensor2 g h p') =
      log (g p.1 / g p'.1) + log (h p.2 / h p'.2) := by
  simp only [tensor2,log_div (mul_pos (hg _) (hh _)).ne' (mul_pos (hg _) (hh _)).ne',
    log_mul (hg _).ne' (hh _).ne',log_div (hg _).ne' (hg _).ne',log_div (hh _).ne' (hh _).ne']
  ring

lemma Packet.pair (hg : Packet g u K) (hh : Packet h v L) {p p' : Phase d} {r θ : ℝ}
    (hf : Flight p p' r θ) :
    log (tensor2 g h p / tensor2 g h p') ≤
      ((K+L)*spread (u,v) p) * (r*θ+(r*θ)^2) := by
  have hz := mul_pos hf.pos hf.ang.1
  have hk := zero_lt_one.trans_le hg.scale
  have hl := zero_lt_one.trans_le hh.scale
  rw [pair_log hg.pos hh.pos]
  apply le_trans (add_le_add (hg.shift _ _ _ hf.left) (hh.shift _ _ _ hf.right))
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [spread]
  nlinarith [norm_nonneg (p.1-u),norm_nonneg (p.2-v)]

end P23081.V3

