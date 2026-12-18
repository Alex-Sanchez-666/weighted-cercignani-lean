import Recentering
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def tandem (g : Vel d → ℝ) (u : Vel d) :=
  (1/2:ℝ) • (displaced g u + displaced g (-u))

variable {g : Vel d → ℝ} {K J A R e : ℝ} {n : ℕ} {u : Vel d}

lemma OrdinarySupply.comparison (s : OrdinarySupply g e n K J A)
    (hu : 1 ≤ ‖u‖) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, g x ≤ L * tandem g u x := by
  let L := exp (J * log (1+‖u‖^2))
  have hL : 0 < L := exp_pos _
  refine ⟨2*L,by positivity,?_⟩
  intro x
  have hi := s.flat x (x-u) ‖u‖ (by simp) hu
  rw [Real.log_le_iff_le_exp (div_pos (s.pop.strict _) (s.pop.strict _)),
    div_le_iff₀ (s.pop.strict _)] at hi
  change g x ≤ L * g (x-u) at hi
  simp only [tandem,Pi.smul_apply,smul_eq_mul,Pi.add_apply,displaced]
  linarith [mul_nonneg hL.le (s.pop.pos (x- -u))]

lemma OrdinarySupply.widen (s : OrdinarySupply g e n K J A) (hu : 1 ≤ ‖u‖) :
    ∃ K' A', OrdinarySupply (tandem g u) (e+‖u‖^2) n K' J A' := by
  obtain ⟨L,hL,hl⟩ := s.comparison hu
  have h₁ := (s.data.displace u).recenter (R:=‖u‖) rfl
  have h₂ := (s.data.displace (-u)).recenter (norm_neg u)
  have h₃ := (h₁.blend h₂).scaled (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hi := ((s.pop.shifted s.pop.even u).add (s.pop.shifted s.pop.even (-u))).scaled
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [norm_neg,show (1/2:ℝ)*(1+1) = 1 by norm_num,
    show (1/2:ℝ)*(e+‖u‖^2+(e+‖u‖^2)) = e+‖u‖^2 by ring] at hi
  have hh := s.pop.nonneg
  refine ⟨_,A*L,⟨hi,h₃.pos,?_,by positivity,?_⟩,h₃,?_,?_,s.jpos,?_,mul_pos s.apos hL⟩
  · intro x
    change (1/2:ℝ)*(g (-x-u)+g (-x- -u)) = (1/2:ℝ)*(g (x-u)+g (x- -u))
    rw [show -x-u = -(x- -u) by abel,show -x- -u = -(x-u) by abel,
      s.pop.even,s.pop.even,add_comm]
  · obtain ⟨c,hc,hc'⟩ := s.pop.local_floor
    exact ⟨c/L,div_pos hc hL,fun x hx => (div_le_iff₀ hL).mpr
      (by rw [mul_comm]; exact (hc' x hx).trans (hl x))⟩
  · intro t lo up
    have hk := centerCost_le s.data.scale (norm_nonneg u) n
    exact (s.cold t lo up).weaken (by linarith [s.data.scale])
  · exact ((s.flat.displaced' u).plus (s.flat.displaced' (-u)) h₁.pos h₂.pos).scaled (by norm_num)
  intro t lo up x
  rw [mul_assoc]
  exact (s.cover t lo up x).trans (mul_le_mul_of_nonneg_left (hl x) s.apos.le)

theorem energetic_supply (hd : 2 ≤ d) (n : ℕ) :
    ∃ (g : Vel d → ℝ) (e K J A : ℝ), OrdinarySupply g e n K J A ∧ (d:ℝ) ≤ e := by
  obtain ⟨g,e,K,J,A,s⟩ := power_supply d n
  obtain ⟨u,hu⟩ := flight_center hd (Nat.cast_nonneg d)
  have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨K',A',hs⟩ := s.widen (u:=u) (hu ▸ h)
  exact ⟨_,_,_,_,_,hs,by rw [hu]; nlinarith [s.pop.nonneg]⟩

end P23081.V3

