import ColdPacket
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g h : Vel d → ℝ} {K J t a : ℝ} {n : ℕ} {x : Vel d}

lemma log_add_dom {a b c d L : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hf : log (a/b) ≤ L) (hg : log (c/d) ≤ L) : log ((a+c)/(b+d)) ≤ L := by
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity),mul_add]
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hb] at hf
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hd] at hg
  exact add_le_add hf hg

lemma PacketData.blend (hg : PacketData g x n K) (hh : PacketData h x n K) :
    PacketData (g+h) x n (K+K) := by
  have hp := zero_lt_one.trans_le hg.scale
  have hs := hg.weaken (le_add_of_nonneg_right hp.le)
  have hr := hh.weaken (le_add_of_nonneg_right hp.le)
  refine ⟨⟨hg.meas.add hh.meas,fun _ => add_pos (hg.pos _) (hh.pos _),hs.scale,?_⟩,?_⟩
  · intro v w z hz
    exact log_add_dom (hg.pos _) (hg.pos _) (hh.pos _) (hh.pos _)
      (hs.shift v w z hz) (hr.shift v w z hz)
  intro v
  rw [Pi.add_apply,mul_add]
  exact add_le_add (hg.decay v) (hh.decay v)

lemma PacketData.displace (hg : PacketData g 0 n K) (u : Vel d) :
    PacketData (displaced g u) u n K := by
  refine ⟨⟨hg.meas.comp (show Measurable (fun x => x-u) by fun_prop),fun _ => hg.pos _,hg.scale,?_⟩,?_⟩
  · intro v w z hz
    have hi := hg.shift (v-u) (w-u) z (by simpa using hz)
    rw [sub_zero] at hi
    exact hi
  intro v
  simpa [displaced] using hg.decay (v-u)

lemma PacketData.bounded (hg : PacketData g x n K) (v : Vel d) : g v ≤ K := by
  exact (le_mul_of_one_le_left (hg.pos v).le
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (v-x))))).trans (hg.decay v)

lemma FlatLoss.displaced' (hh : FlatLoss g J) (u : Vel d) :
    FlatLoss (displaced g u) J := by
  intro x y z hz ht
  exact hh (x-u) (y-u) z (by simpa using hz) ht

lemma FlatLoss.weaken (hh : FlatLoss g J) (hj : J ≤ K) : FlatLoss g K := by
  intro v w z hz ht
  exact (hh v w z hz ht).trans (mul_le_mul_of_nonneg_right hj
    (log_nonneg (le_add_of_nonneg_right (sq_nonneg _))))

end P23081.V3

