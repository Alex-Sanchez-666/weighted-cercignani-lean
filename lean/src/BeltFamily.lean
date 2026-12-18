import BeltMass
import GrazingAngles
import GrazingMass
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

structure BeltScale (S : ℝ → ℝ) : Prop where
  meas : Measurable S
  small : ∀ r, 0 < r → SmallAngle (S r)

def adaptiveBelt (d : ℕ) (ν : ℝ) (S : ℝ → ℝ) : Kernel := fun r => belt d ν (S r)

def BeltBound (γ ν : ℝ) (F : Phase d → ℝ) (D : ℝ≥0∞) :=
  ∀ S : ℝ → ℝ, BeltScale S → dirForm (coupled γ (adaptiveBelt d ν S)) F ≤ D

lemma BeltScale.family (hs : BeltScale S) (hd : 2 ≤ d) (ν : ℝ) :
    AngularFamily d (adaptiveBelt d ν S) := by
  refine ⟨?_,fun r hr => belt_angular hd _ (hs.small r hr)⟩
  have hm : Measurable (fun x : ℝ × ℝ => S x.1) := hs.meas.comp measurable_fst
  have hi : MeasurableSet {x : ℝ × ℝ | x.2 ∈ Ioo (S x.1) (2*S x.1)} :=
    (measurableSet_lt hm measurable_snd).inter (measurableSet_lt measurable_snd (hm.const_mul _))
  exact ((hm.pow_const (-1-ν)).div (measurable_snd.sin.pow_const (d-2))).indicator hi

lemma constant_scale (ht : SmallAngle t) : BeltScale (fun _ => t) :=
  ⟨measurable_const,fun _ _ => ht⟩

def followScale (L r : ℝ) := L / max (4*L) r

lemma follow_small (hL : 1 ≤ L) : BeltScale (followScale L) := by
  refine ⟨by unfold followScale; fun_prop,fun r hr => ?_⟩
  have hp : 0 < L := by linarith
  exact ⟨div_pos hp (by positivity),
    (div_le_iff₀ (by positivity : 0 < max (4*L) r)).mpr (by linarith [le_max_left (4*L) r])⟩

lemma follow_exact (h : 4*L ≤ r) : followScale L r = L/r := by
  rw [followScale,max_eq_right h]

lemma belt_zero (d : ℕ) (ν : ℝ) (ht : SmallAngle t) : belt d ν t 0 = 0 := by
  unfold belt strip
  rw [indicator_of_notMem (show (0:ℝ) ∉ Ioo t (2*t) from fun h => lt_asymm ht.1 h.1)]

end P23081.V3

