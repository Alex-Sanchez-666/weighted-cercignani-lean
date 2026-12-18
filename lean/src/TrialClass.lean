import TrialData
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def trialMax (d : ℕ) (C : ℝ) := 2^d + C

variable {g : Vel d → ℝ} {u : Vel d} {e R τ a t C H₀ : ℝ}

lemma Population.trial_even (h : Population g e) (u : Vel d) (τ a t : ℝ) (x : Vel d) :
    trial g u τ a t (-x) = trial g u τ a t x := by
  have h₁ : g (-x-u) = g (x- -u) := by
    rw [show -x-u = -(x- -u) by abel,h.even]
  have h₂ : g (-x- -u) = g (x-u) := by
    rw [show -x- -u = -(x-u) by abel,h.even]
  simp only [trial_split,supplement,displaced,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cool_even,
    h.even,h₁,h₂,add_comm (g (x- -u)) (g (x-u))]

lemma Balanced.test_lower (b : Balanced d e R τ a t) (h : Population g e) (u x : Vel d) :
    (1-portion τ a)*cool t x ≤ trial g u τ a t x ∧
    a*g (x-u) ≤ trial g u τ a t x := by
  have hh := mul_nonneg b.tail (h.pos x)
  have hi := mul_nonneg b.hot.le (h.pos (x-u))
  have hj := mul_nonneg b.hot.le (h.pos (x- -u))
  have hk := mul_pos b.cold_pos (cool_pos (zero_lt_one.trans_le b.low) x)
  simp only [trial_split,supplement,displaced,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith

lemma Balanced.test_pos (b : Balanced d e R τ a t) (h : Population g e) (u x : Vel d) :
    0 < trial g u τ a t x :=
  (mul_pos b.hot (h.strict _)).trans_le (b.test_lower h u x).2

lemma Balanced.test_max (b : Balanced d e R τ a t) (h : Population g e)
    (hm : ∀ x, g x ≤ C) (u x : Vel d) :
    trial g u τ a t x ≤ trialMax d C := by
  have hp := zero_lt_one.trans_le b.low
  have hc := (mul_le_of_le_one_left (cool_pos hp x).le b.cold_le).trans (cool_upper b.low x)
  have ht := (mul_le_of_le_one_right (by positivity) (maxwell_one x)).trans
    (pow_le_pow_left₀ hp.le b.high d)
  rw [trial_split,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply add_le_add (hc.trans ht)
  simp only [supplement,Pi.add_apply,Pi.smul_apply,smul_eq_mul,displaced]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hm x) b.tail)
    (mul_le_mul_of_nonneg_left (add_le_add (hm _) (hm _)) b.hot.le))
  have he := mul_le_of_le_one_left ((h.pos x).trans (hm x)) b.small.le
  unfold portion at he
  linarith

theorem Balanced.in_class (b : Balanced d e R τ a t) (h : Population g e)
    (hd : 2 ≤ d) (h₀ : 0 < H₀) (hu : ‖u‖ = R) (hm : ∀ x, g x ≤ C)
    (hc : d*log t + massFee d (trialMax d C)*portion τ a + heat e R τ a ≤ H₀) :
    Gas H₀ (trial g u τ a t) := by
  haveI : NeZero d := ⟨by omega⟩
  apply (b.stats h hu).gas hd h₀ (h.trial_even u τ a t)
  rw [trial_split]
  refine (mixture_entropy (h.supplement_stats hu b.tail b.hot.le) b.low b.cold_pos b.cold_le
    (sub_add_cancel _ _) (U:=trialMax d C) ?_).trans (ENNReal.ofReal_le_ofReal hc)
  intro x
  have ht := b.test_max h hm u x
  rw [trial_split] at ht
  exact ht

end P23081.V3

