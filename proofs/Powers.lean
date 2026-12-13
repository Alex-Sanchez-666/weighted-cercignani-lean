import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Set Filter Topology
namespace P23081

abbrev Terms := List (ℝ × ℝ)
def ev (f : ℝ → ℝ) : Terms → ℝ
  | [] => 0
  | (p,c) :: l => c * f p + ev f l

def lower (p : ℝ) (l : Terms) : Terms := l.map fun (q,c) => (q, c*(q-p))

theorem euler (l : Terms) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ev (fun q => y ^ q) l)
      (ev (fun q => q * x ^ (q-1)) l) x := by
  induction l with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons a l ih =>
    rcases a with ⟨q,c⟩
    exact ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).const_mul c).add ih

theorem lower_ev (l : Terms) (p x : ℝ) (hx : 0 < x) :
    ev (fun q => x ^ q) (lower p l) =
    x * ev (fun q => q * x ^ (q-1)) l - p * ev (fun q => x ^ q) l := by
  induction l with
  | nil => simp [lower,ev]
  | cons a l ih =>
    rcases a with ⟨q,c⟩
    simp only [lower,List.map_cons,ev] at *
    rw [ih, Real.rpow_sub_one hx.ne']
    field_simp
    ring

theorem restore (l : Terms) (p : ℝ) (f g : ℝ → ℝ) (c : ℝ) (h : f p = c * g p) :
    ev (fun q => (f q - c * g q) / (q-p)) (lower p l) = ev f l - c * ev g l := by
  induction l with
  | nil => simp [lower,ev]
  | cons a l ih =>
    rcases a with ⟨q,b⟩
    simp only [lower,List.map_cons,ev] at *
    rw [ih]
    by_cases he : q = p
    · subst q
      rw [h]
      ring
    · have hn := sub_ne_zero.mpr he
      field_simp
      ring

/-- Any identity of real powers on a positive open interval is coefficientwise.
Repeated exponents and zero coefficients are allowed. -/
theorem transfer (a b : ℝ) (ha : 0 < a) (hab : a < b) (l : Terms)
    (h : ∀ x ∈ Ioo a b, ev (fun q => x ^ q) l = 0) (f : ℝ → ℝ) : ev f l = 0 := by
  cases l with
  | nil => rfl
  | cons t l =>
    rcases t with ⟨p,d⟩
    have hl : ∀ x ∈ Ioo a b, ev (fun q => x ^ q) (lower p l) = 0 := by
      intro x hx
      have hp := ha.trans hx.1
      have hz : (fun y : ℝ => ev (fun q => y ^ q) ((p,d)::l)) =ᶠ[𝓝 x] fun _ => 0 :=
        (isOpen_Ioo.eventually_mem hx).mono h
      have hd := (euler ((p,d)::l) x hp).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hz)
      have hu := h x hx
      simp only [ev] at hd hu
      rw [lower_ev l p x hp]
      rw [Real.rpow_sub_one hp.ne'] at hd
      field_simp at hd
      linear_combination hd - p * hu
    obtain ⟨x,hx⟩ : ∃ x, x ∈ Ioo a b := exists_between hab
    have hp := ha.trans hx.1
    let g : ℝ → ℝ := fun q => x ^ q
    let c := f p / g p
    have he : f p = c * g p := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp p).ne').symm
    have ht := transfer a b ha hab (lower p l) hl (fun q => (f q - c*g q)/(q-p))
    rw [restore l p f g c he] at ht
    have hu : d * g p + ev g l = 0 := h x hx
    rw [ev,he]
    linear_combination ht + c * hu
termination_by l.length
decreasing_by subst_vars; simp [lower]
end P23081
