import MixCap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure Population (g : Vel d → ℝ) (e : ℝ) : Prop extends Stats g 1 e where
  strict : ∀ x, 0 < g x
  even : ∀ x, g (-x) = g x
  nonneg : 0 ≤ e
  local_floor : ∃ c : ℝ, 0 < c ∧ ∀ x, ‖x‖ ≤ 1 → c ≤ g x

def portion (τ a : ℝ) := τ + 2*a
def heat (e R τ a : ℝ) := portion τ a * e + 2*a*R^2
def supplement (g : Vel d → ℝ) (u : Vel d) (τ a : ℝ) :=
  τ • g + a • (displaced g u + displaced g (-u))
def background (g : Vel d → ℝ) (τ a t : ℝ) :=
  (1-portion τ a) • cool t + τ • g
def trial (g : Vel d → ℝ) (u : Vel d) (τ a t : ℝ) :=
  trio (background g τ a t) (displaced g u) (displaced g (-u)) a

structure Balanced (d : ℕ) (e R τ a t : ℝ) : Prop where
  shell : 1 ≤ R
  tail : 0 ≤ τ
  hot : 0 < a
  small : portion τ a < 1
  low : 1 ≤ t
  high : t ≤ 2
  exact_energy : (1-portion τ a)*(d/t^2) + heat e R τ a = d

variable {g : Vel d → ℝ} {u : Vel d} {e R τ a t : ℝ}

lemma trial_split (g : Vel d → ℝ) (u : Vel d) (τ a t : ℝ) :
    trial g u τ a t = (1-portion τ a) • cool t + supplement g u τ a := add_assoc _ _ _

lemma Population.supplement_stats (h : Population g e)
    (hu : ‖u‖ = R) (ht : 0 ≤ τ) (ha : 0 ≤ a) :
    Stats (supplement g u τ a) (portion τ a) (heat e R τ a) := by
  have hi := (h.scaled ht).add
    (((h.shifted h.even u).add (h.shifted h.even (-u))).scaled ha)
  rw [norm_neg,hu] at hi
  convert hi using 1
  · unfold portion; ring
  · unfold heat portion; ring

lemma Balanced.mass_nonneg (b : Balanced d e R τ a t) : 0 ≤ portion τ a :=
  add_nonneg b.tail (mul_nonneg (by norm_num) b.hot.le)

lemma Balanced.cold_pos (b : Balanced d e R τ a t) : 0 < 1-portion τ a :=
  sub_pos.mpr b.small

lemma Balanced.cold_le (b : Balanced d e R τ a t) : 1-portion τ a ≤ 1 :=
  sub_le_self _ b.mass_nonneg

lemma Balanced.hot_le (b : Balanced d e R τ a t) : a ≤ 1 := by
  have he := b.small; unfold portion at he; linarith [b.tail,b.hot]

lemma Balanced.tail_le (b : Balanced d e R τ a t) : τ ≤ 1 := by
  have he := b.small; unfold portion at he; linarith [b.hot]

lemma Balanced.stats [NeZero d] (b : Balanced d e R τ a t) (h : Population g e)
    (hu : ‖u‖ = R) : Stats (trial g u τ a t) 1 d := by
  rw [trial_split]
  have ht := ((cool_stats (d:=d) (zero_lt_one.trans_le b.low)).scaled b.cold_pos.le).add
    (h.supplement_stats hu b.tail b.hot.le)
  rw [mul_one,sub_add_cancel,b.exact_energy] at ht
  exact ht

end P23081.V3

