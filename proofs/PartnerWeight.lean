import PartnerOrder
open MeasureTheory Set
namespace P23081
variable {s k : ℕ} {w : Cloud → ENNReal}

def insertPartner (j : Fin (k+1)) (p : GasState) (y : GasTuple k) : GasTuple (k+1) :=
  Fin.insertNth (α := fun _ => GasState) j p y

theorem partnerWeight (hw : ExchangeableWeight w) (x : GasTuple s) (y : GasTuple k)
    (j : Fin (k+1)) (p : GasState) :
    joinWeight w (Fin.cons p x,y) = joinWeight w (x,insertPartner j p y) := by
  apply exchangePack hw _ _ ((tupleOrder (s+1) k).symm.trans
    ((partnerOrder s j).trans (tupleOrder s (k+1))))
  intro i
  obtain ⟨a,rfl⟩ := (tupleOrder (s+1) k).surjective i
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  cases a with
  | inl i =>
    cases i using Fin.cases with
    | zero => rw [tupleJoinLeft,Fin.cons_zero,partnerZero,tupleJoinRight,insertPartner,Fin.insertNth_apply_same]
    | succ i => rw [tupleJoinLeft,Fin.cons_succ,partnerSucc,tupleJoinLeft]
  | inr i => rw [tupleJoinRight,partnerRest,tupleJoinRight,insertPartner,Fin.insertNth_apply_succAbove]

theorem partnerSlice (hw : ExchangeableWeight w) (x : GasTuple s)
    (j : Fin (k+1)) (p : GasState) :
    (∫⁻ y : GasTuple k, joinWeight w (x,insertPartner j p y)) =
      sliceMass w k (Fin.cons p x) := by
  exact lintegral_congr fun y => (partnerWeight hw x y j p).symm

theorem partnerSum (hw : ExchangeableWeight w) (x : GasTuple s)
    (k : ℕ) (p : GasState) :
    (∑ j : Fin (k+1), ∫⁻ y : GasTuple k, joinWeight w (x,insertPartner j p y)) =
      (k+1 : ENNReal) * sliceMass w k (Fin.cons p x) := by
  simp [partnerSlice hw,nsmul_eq_mul]
end P23081
