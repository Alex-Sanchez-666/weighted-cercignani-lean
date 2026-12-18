import SpatialContact
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
noncomputable def spatialRadius := treeRadius + gasRadius * exp (3/8)
noncomputable def spatialSlope := 1 + 2 * spatialRadius * treeRate
noncomputable def spatialWindow := (1/16)/spatialSlope

theorem radiusIncrease : treeRadius ≤ spatialRadius :=
  le_add_of_nonneg_right (mul_nonneg gasRadiusPos.le (exp_pos _).le)

theorem spatialRadiusOne : 1 ≤ spatialRadius := treeRadiusOne.trans radiusIncrease

theorem slopeIncrease : treeSlope ≤ spatialSlope := add_le_add le_rfl
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left radiusIncrease (by norm_num)) treeRateNonneg)

theorem spatialSlopePos : 0 < spatialSlope := treeSlopePos.trans_le slopeIncrease

theorem spatialWindowPos : 0 < spatialWindow := div_pos (by norm_num) spatialSlopePos

theorem spatialSmall (ht : t ≤ spatialWindow) : spatialSlope*t ≤ 1/16 :=
  (le_div_iff₀' spatialSlopePos).mp ht

theorem windowShort : spatialWindow ≤ treeWindow :=
  div_le_div_of_nonneg_left (by norm_num) treeSlopePos slopeIncrease

noncomputable def spatialBase (l t : ℝ) (x : GasTuple s) :=
  l^s * tupleDensity freeCloud t x

noncomputable def broadBase (x : GasTuple s) :=
  treeCap spatialRadius spatialSlope 0 (treeEnergy x) s

noncomputable def blended (l M t : ℝ) (x : GasTuple s) :=
  spatialBase l t x + M * broadBase x

noncomputable def growing (D E t : ℝ) := D * exp (spatialSlope*t*E)

theorem spatialNonneg (hl : 0 ≤ l) (t : ℝ) (x : GasTuple s) : 0 ≤ spatialBase l t x :=
  mul_nonneg (pow_nonneg hl _) (Finset.prod_nonneg fun _ _ => (freePositive _ _ _).le)

theorem broadNonneg (x : GasTuple s) : 0 ≤ broadBase x :=
  treeCapNonneg (zero_le_one.trans spatialRadiusOne) _ _ _ _

theorem blendedNonneg (hl : 0 ≤ l) (hm : 0 ≤ M) (t : ℝ) (x : GasTuple s) :
    0 ≤ blended l M t x :=
  add_nonneg (spatialNonneg hl _ _) (mul_nonneg hm (broadNonneg _))

theorem blendedPath (hd : 0 ≤ d) (hl : 0 ≤ l) (M : ℝ)
    (hy : ParticlePath d r (packSector s y) t (packSector s x)) :
    blended l M r y ≤ blended l M t x := by
  have he : treeEnergy y = treeEnergy x := hy.kinetic.symm
  unfold blended broadBase spatialBase
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (freeTuplePath hd hy) (pow_nonneg hl _)) le_rfl

theorem blendedFree (l M r t : ℝ) (x : GasTuple s) :
    blended l M r (freeTrack t x r) = blended l M t x := by
  have he : treeEnergy (freeTrack t x r) = treeEnergy x := rfl
  unfold blended broadBase spatialBase tupleDensity
  rw [he]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  simp only [gasSection,freeTrack,freeCloud,back,sub_sub,← add_smul,sub_add_cancel]

theorem growingNonneg {D : ℝ} (hd : 0 ≤ D) (E t : ℝ) : 0 ≤ growing D E t :=
  mul_nonneg hd (exp_pos _).le

theorem growingLower {D : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E) (ht : 0 ≤ t) : D ≤ growing D E t :=
  le_mul_of_one_le_right hd (one_le_exp (by have := spatialSlopePos; positivity))

theorem broadGrowing (x : GasTuple s) (t : ℝ) :
    growing (broadBase x) (treeEnergy x) t = treeCap spatialRadius spatialSlope t (treeEnergy x) s := by
  unfold growing broadBase treeCap decay
  rw [mul_assoc,← exp_add]
  ring_nf
end P23081
