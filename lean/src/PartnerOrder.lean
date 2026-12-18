import IncomingSymmetry
open MeasureTheory Set
namespace P23081
variable {s k : ℕ}

def partnerOrder (s : ℕ) (j : Fin (k+1)) :
    Fin (s+1) ⊕ Fin k ≃ Fin s ⊕ Fin (k+1) :=
  (Equiv.sumCongr ((finSuccEquiv s).trans (Equiv.optionEquivSumPUnit.{0,0} (Fin s))) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit.{0,0} (Fin k)).symm.trans
        (finSuccEquiv' j).symm))))

theorem partnerZero (j : Fin (k+1)) :
    partnerOrder s j (.inl 0) = .inr j := by
  simp [partnerOrder,Equiv.optionEquivSumPUnit]

theorem partnerSucc (j : Fin (k+1)) (i : Fin s) :
    partnerOrder s j (.inl i.succ) = .inl i := by
  simp [partnerOrder,Equiv.optionEquivSumPUnit]

theorem partnerRest (j : Fin (k+1)) (i : Fin k) :
    partnerOrder s j (.inr i) = .inr (j.succAbove i) := by
  simp [partnerOrder,Equiv.optionEquivSumPUnit]

theorem tupleJoinLeft (x : GasTuple s) (y : GasTuple k) (i : Fin s) :
    tupleJoin (x,y) (tupleOrder s k (.inl i)) = x i :=
  congrArg (fun z : GasTuple s × GasTuple k => z.1 i)
    ((tupleSplit (tupleOrder s k)).apply_symm_apply (x,y))

theorem tupleJoinRight (x : GasTuple s) (y : GasTuple k) (i : Fin k) :
    tupleJoin (x,y) (tupleOrder s k (.inr i)) = y i :=
  congrArg (fun z : GasTuple s × GasTuple k => z.2 i)
    ((tupleSplit (tupleOrder s k)).apply_symm_apply (x,y))

theorem exchangePack {w : Cloud → ENNReal} (hw : ExchangeableWeight w)
    (x : GasTuple s) (y : GasTuple k) (e : Fin s ≃ Fin k) (h : ∀ i, x i = y (e i)) :
    w (packSector s x) = w (packSector k y) := by
  have he : s = k := by simpa using Fintype.card_congr e
  subst k
  rw [show x = y ∘ e from funext h,hw]
end P23081
