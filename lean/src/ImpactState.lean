import ImpactFlux
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {d r : ℝ} {a v w n : R3} {x : GasTuple s} {i : Fin s}

theorem impactState (j : Fin (k+1)) (y : GasTuple k)
    (hx : (x i).1 = a + r • v) :
    atImpact r (impactMap a v d j (toIntercept r y,w,r,n)) =
      insertPartner j ((x i).1 - d • n,w) y := by
  funext l
  change travel 0 r (insertPartner j (freePartner a v d r w n) (toIntercept r y) l) = _
  cases l using Fin.succAboveCases j with
  | x =>
    rw [insertPartner,insertPartner,Fin.insertNth_apply_same,Fin.insertNth_apply_same,hx]
    simp [freePartner,travel,back,smul_sub]
    abel
  | p l =>
    rw [insertPartner,insertPartner,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
    exact congrFun (impactCancel r y) l

theorem impactInward (j : Fin (k+1)) (y : GasTuple k)
    (hx : (x i).1 = a + r • v) (hv : (x i).2 = v) (hs : inner ℝ (v-w) n < 0) :
    parentAtHit x i w n = x ∧
    insertPartner j (partnerAtHit d x i w n) y =
      atImpact r (impactMap a v d j (toIntercept r y,w,r,n)) := by
  rw [impactState j y hx]
  have hk : backwardKick (x i).2 w n = 0 := by rw [hv,backwardKick,if_neg (not_lt.mpr hs.le)]
  constructor
  · funext l
    simp [parentAtHit,hk]
  simp [partnerAtHit,hk]

theorem impactOutward (hn : ‖n‖ = 1) (hv : (x i).2 = v) (hs : 0 < inner ℝ (v-w) n) :
    let u := (parentAtHit x i w n i).2
    let z := (partnerAtHit d x i w n).2
    inner ℝ (u-z) n < 0 ∧ u-kick u z n = v ∧ z+kick u z n = w := by
  simp only [parentAtHit,partnerAtHit,if_true,hv]
  rw [restoreKick v w n hn hs]
  exact ⟨kickIncoming hn hs.ne',by abel,by abel⟩
end P23081
