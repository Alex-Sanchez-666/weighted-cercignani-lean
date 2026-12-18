import KernelMajorant
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def Decays (g : Vel d → ℝ) (u : Vel d) (n : ℕ) (C : ℝ) :=
  ∀ x, (1+‖x-u‖)^n * g x ≤ C

variable {g h : Vel d → ℝ} {u v : Vel d} {C D : ℝ} {n N : ℕ}

lemma Decays.weaken (hh : Decays g u n C) (hg : ∀ x, 0 ≤ g x) (hn : N ≤ n)
    (hd : C ≤ D) : Decays g u N D := by
  intro x
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (le_add_of_nonneg_right (norm_nonneg _)) hn) (hg x)).trans ((hh x).trans hd)

lemma Decays.pay (hh : Decays g u (n+(d+1)) C) (x : Vel d) :
    (1+‖x-u‖)^n * g x ≤ C * algebraic (d+1) (x-u) := by
  rw [algebraic,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
  exact hh x

lemma Decays.pair (hh : Decays g u (n+(d+1)) C) (hj : Decays h v (n+(d+1)) D)
    (hg : ∀ x, 0 < g x) (hp : ∀ x, 0 < h x) (p : Phase d) :
    spread (u,v) p^n * tensor2 g h p ≤
      (C*D) * (algebraic (d+1) (p.1-u) * algebraic (d+1) (p.2-v)) := by
  have hu := hg p.1
  have hv := hp p.2
  have hc := hh.pay (n:=n) p.1
  have hd := hj.pay (n:=n) p.2
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (spread_pos (u,v) p).le (spread_product _ _) n) (mul_pos hu hv).le)
  rw [mul_pow,mul_mul_mul_comm _ _ (g p.1),mul_mul_mul_comm C]
  exact mul_le_mul hc hd (by positivity) ((by positivity : 0 ≤ (1+‖p.1-u‖)^n * g p.1).trans hc)

end P23081.V3

