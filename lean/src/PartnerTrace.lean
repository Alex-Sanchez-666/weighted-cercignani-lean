import PartnerWeight
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {d : ℝ}

noncomputable def parentAtHit (x : GasTuple s) (i : Fin s) (w n : R3) : GasTuple s :=
  fun j => ((x j).1,(x j).2 - if j = i then backwardKick (x i).2 w n else 0)

noncomputable def partnerAtHit (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) : GasState :=
  ((x i).1 - d • n,w + backwardKick (x i).2 w n)

noncomputable def partnerTrace (f : GasField) (d t : ℝ) (x : GasTuple s) (i : Fin s)
    (w n : R3) (j : Fin (k+1)) (y : GasTuple k) :=
  joinWeight (incomingWeight f d t)
    (parentAtHit x i w n,insertPartner j (partnerAtHit d x i w n) y)

theorem partnerMarginal (hd : 0 < d) (f : GasField) (t : ℝ) (x : GasTuple s)
    (i : Fin s) (w n : R3) (j : Fin (k+1)) :
    (∫⁻ y, partnerTrace f d t x i w n j y).toReal =
      rawTerm f d k (s+1) t (attachParticle d x i w n) :=
  congrArg ENNReal.toReal (partnerSlice (incomingSymmetric hd f t) (parentAtHit x i w n)
    j (partnerAtHit d x i w n))

noncomputable def partnerCurrent (f : GasField) (d t : ℝ) (x : GasTuple s) (i : Fin s)
    (j : Fin (k+1)) :=
  ∫ w : R3, ∫ n, d^2 * (inner ℝ ((x i).2-w) n *
    (∫⁻ y, partnerTrace f d t x i w n j y).toReal) ∂surface

theorem partnerCurrentEq (hd : 0 < d) (f : GasField) (t : ℝ) (x : GasTuple s)
    (i : Fin s) (j : Fin (k+1)) :
    partnerCurrent f d t x i j = d^2 * signedBranch d (rawTerm f d k (s+1) t) x i := by
  unfold partnerCurrent signedBranch
  simp_rw [partnerMarginal hd,integral_const_mul]

theorem allPartnerCurrent (hd : 0 < d) (f : GasField) (t : ℝ) (x : GasTuple s)
    (i : Fin s) (k : ℕ) :
    (∑ j : Fin (k+1), partnerCurrent f d t x i j) =
      ((k+1:ℝ)*d^2) * signedBranch d (rawTerm f d k (s+1) t) x i := by
  simp [partnerCurrentEq hd,nsmul_eq_mul,mul_assoc]

theorem sectorLawPartners (hd : 0 < d) (f : GasField) (t : ℝ) (x : GasTuple s)
    (y : ℝ → GasTuple s) :
    SectorLaw f d t x y ↔ ∀ k : ℕ,
      rawTerm f d (k+1) s t x - rawTerm f d (k+1) s 0 (y 0) =
        ∫ r in Ioc 0 t, ∑ i : Fin s, ∑ j : Fin (k+1), partnerCurrent f d r (y r) i j := by
  unfold SectorLaw fluxAlong
  simp_rw [allPartnerCurrent hd,← Finset.mul_sum,integral_const_mul]
end P23081
