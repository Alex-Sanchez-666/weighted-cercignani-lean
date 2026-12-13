import TrackBalance
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ} {x : GasTuple s} {i : Fin s} {w n : R3}
attribute [local fun_prop] DifferentiableAt.inner

theorem Route.safeEnd {a b : ℝ} {p v q u : Fin s → R3}
    (h : Route d a p v b q u) (hd : 0 < d) (r : ℝ)
    (hr : RegularRay d (intercept (a+r) p v)) :
    RegularRay d (intercept (b+r) q u) := by
  induction h with
  | @leg a b p v h =>
    have hh := interceptDrift p v (a+r) (b+r)
    rw [add_sub_add_right_eq_sub] at hh
    rwa [hh]
  | join _ hb _ ha hc => exact hc (hb.transfer hd (ha hr))

noncomputable def sweepRay (r : ℝ) (z : GasTuple s) :=
  intercept r (fun k => (z k).1) (-(fun k => (z k).2))

theorem sweepSafe {z : GasTuple s} (hd : 0 < d) {r : ℝ}
    (hr : RegularRay d (sweepRay r z)) (t : ℝ) : ¬ breaksBefore d t z := by
  rintro ⟨b,_,y,v,h,hs⟩
  exact (h.safeEnd hd r (by rw [zero_add]; exact hr)).nonsingular hs

noncomputable def sweepDecode (d : ℝ) (i : Fin s) (b : Bool) (z : GasTuple (s+1)) :
    GasTuple (s+1) :=
  let r := exitRoot d i.succ 0 z
  let n := exitNormal d i.succ 0 z
  let v := fun k => -(z k).2
  let u := if b then bounce v i.succ 0 n else v
  Fin.cons (r • n,u 0) (fun k => ((z k.succ).1 + r • (z k.succ).2,u k.succ))

theorem sweepDiff {z : GasTuple (s+1)} (h : transverse d i.succ 0 z) (b : Bool) :
    DifferentiableAt ℝ (sweepDecode d i b) z := by
  have ht := rootDiff h
  have hn : DifferentiableAt ℝ (exitNormal d i.succ 0) z := by
    unfold exitNormal sepX sepV; fun_prop
  have hu (k : Fin (s+1)) : DifferentiableAt ℝ
      (fun y : GasTuple (s+1) => if b then bounce (fun l => -(y l).2) i.succ 0
        (exitNormal d i.succ 0 y) k else -(y k).2) z := by
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true]
    · fun_prop
    unfold bounce kick
    by_cases hi : k = i.succ
    · simp only [if_pos hi]; fun_prop
    by_cases hj : k = 0
    · simp only [if_neg hi,if_pos hj]; fun_prop
    simp only [if_neg hi,if_neg hj]; fun_prop
  apply differentiableAt_pi.mpr
  intro k
  cases k using Fin.cases with
  | zero =>
    simp only [sweepDecode,Fin.cons_zero,ite_apply]
    exact (ht.smul hn).prodMk (hu 0)
  | succ k =>
    simp only [sweepDecode,Fin.cons_succ,ite_apply]
    exact DifferentiableAt.prodMk (by fun_prop) (hu k.succ)
end P23081
