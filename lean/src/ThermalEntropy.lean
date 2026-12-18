import HeatDissipation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {x y z a m t : ℝ}

lemma phi_touch (hx : 0 < x) (hz : 0 < z) : phi z + log z * (x-z) ≤ phi x := by
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hz hx)) hx.le
  rw [Real.log_div hz.ne' hx.ne',mul_sub _ (z/x),mul_div_cancel₀ _ hx.ne',mul_one] at hh
  unfold phi; linarith

lemma phi_blend (hx : 0 < x) (hy : 0 < y) (ha : a ∈ Ioo (0:ℝ) 1) :
    phi ((1-a)*x+a*y) ≤ (1-a)*phi x+a*phi y := by
  have hp := ha.1
  have ht := sub_pos.mpr ha.2
  have hz : 0 < (1-a)*x+a*y := by positivity
  linarith only [mul_le_mul_of_nonneg_left (phi_touch hx hz) ht.le,
    mul_le_mul_of_nonneg_left (phi_touch hy hz) hp.le]

def coolInfo (t : ℝ) (x : Vel d) := maxwell x * phi (cool t x / maxwell x)

lemma coolInfo_eq (ht : 0 < t) (x : Vel d) :
    coolInfo t x = ((d:ℝ)*log t-1)*cool t x +
      ((1-t^2)/2)*(‖x‖^2 * cool t x) + maxwell x := by
  have hi := maxwell_pos x
  have hh := cool_pos ht x
  rw [coolInfo,phi,Real.log_div hh.ne' hi.ne',cool_log ht,log_maxwell_eq]
  field_simp
  ring

theorem coolInfo_int [NeZero d] (ht : 0 < t) :
    Integrable (coolInfo (d:=d) t) ∧
    (∫ x : Vel d, coolInfo t x) = d*log t + (d/t^2-d)/2 := by
  have he := funext (coolInfo_eq (d:=d) ht)
  have hs := cool_stats (d:=d) ht
  have hi := hs.int.const_mul ((d:ℝ)*log t-1)
  have hj := hs.eint.const_mul ((1-t^2)/2)
  rw [he]
  refine ⟨(hi.add hj).add M_int,?_⟩
  have hk : Integrable (fun x : Vel d => ((d:ℝ)*log t-1)*cool t x +
      ((1-t^2)/2)*(‖x‖^2*cool t x)) := hi.add hj
  dsimp only
  rw [integral_add hk M_int,integral_add hi hj,
    integral_const_mul,integral_const_mul,hs.mass,hs.energy,M_mass]
  field_simp; ring
end P23081.V3

