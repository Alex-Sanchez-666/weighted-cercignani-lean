import OrbitSphere
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def pt (n : ℕ) (p : Pair d) : Dir d := (step^[n] p).1
def ends (n : ℕ) (p : Pair d) : Pair d := (p.1, pt n p)
def revPath (n : ℕ) (p : Pair d) := step (step^[n] p).swap

@[fun_prop] lemma pt_cont (n : ℕ) : Continuous (pt (d:=d) n) :=
  (step_cont.iterate n).fst

@[fun_prop] lemma ends_cont (n : ℕ) : Continuous (ends (d:=d) n) :=
  continuous_fst.prodMk (pt_cont _)

@[simp] theorem pt_zero (p : Pair d) : pt 0 p = p.1 := rfl
@[simp] theorem pt_one (p : Pair d) : pt 1 p = p.2 := rfl
theorem pt_succ (p : Pair d) (n : ℕ) : pt (n+1) p = (step^[n] p).2 := by
  unfold pt
  rw [iterate_succ_apply']
  rfl

@[simp] theorem iter_chord (p : Pair d) (n : ℕ) : chord (step^[n] p) = chord p :=
  congrFun (iterate_invariant (f:=step) (g:=chord) (funext step_chord) n) p

@[simp] theorem iter_arc (p : Pair d) (n : ℕ) : arc (step^[n] p) = arc p := by simp [arc]
@[simp] theorem swap_arc (p : Pair d) : arc p.swap = arc p := by
  unfold arc chord
  rw [Prod.fst_swap,Prod.snd_swap,real_inner_comm]

@[simp] theorem revPath_arc (p : Pair d) (n : ℕ) : arc (revPath n p) = arc p := by
  simp [revPath]

theorem revPath_preserves (n : ℕ) :
    MeasurePreserving (revPath (d:=d) n) (surfPair d) (surfPair d) :=
  step_preserves.comp (Measure.measurePreserving_swap.comp (step_preserves.iterate n))

theorem reverse_step (p : Pair d) : step (step p).swap = p.swap := by
  apply Prod.ext
  · rfl
  · exact Subtype.ext (Submodule.reflection_reflection _ p.1.val)

theorem reverse_end (p : Pair d) (n : ℕ) : step^[n] (revPath n p) = step p.swap := by
  unfold revPath
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' step n p, reverse_step, iterate_succ_apply, ih]

@[simp] theorem ends_revPath (p : Pair d) (n : ℕ) : ends n (revPath n p) = (ends n p).swap := by
  apply Prod.ext
  · rfl
  · change (step^[n] (revPath n p)).1 = p.1
    rw [reverse_end]; rfl

theorem cos_arc (p : Pair d) : cos (arc p) = chord p := by
  have h : |chord p| ≤ 1 := by simpa [chord] using abs_real_inner_le_norm p.1.val p.2.val
  exact Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2

theorem pt_eval (p : Pair d) (n : ℕ) :
    (pt (n+2) p).val = (2 * chord p) • (pt (n+1) p).val - (pt n p).val := by
  rw [pt_succ,pt_succ,iterate_succ_apply']
  change (turn (rot (step^[n] p).2) (step^[n] p).1).val = _
  rw [rot_formula,real_inner_comm]
  rw [← show chord (step^[n] p) = chord p from iter_chord p n]
  rfl

theorem pt_cos (p : Pair d) (n : ℕ) : chord (ends n p) = cos (n * arc p) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ends,chord]
  | one => simpa [ends,chord] using (cos_arc p).symm
  | more n ih jh =>
    change inner ℝ p.1.val (pt (n+2) p).val = _
    rw [pt_eval,inner_sub_right,real_inner_smul_right]
    change 2 * chord p * chord (ends (n+1) p) - chord (ends n p) = _
    rw [ih, jh, ← cos_arc]
    push_cast
    rw [show ((n:ℝ)+2)*arc p = ((n:ℝ)+1)*arc p + arc p by ring,
        show (n:ℝ)*arc p = ((n:ℝ)+1)*arc p - arc p by ring,cos_add,cos_sub]
    ring

theorem arc_ends {p : Pair d} {n : ℕ} (hn : n * arc p ≤ π) :
    arc (ends n p) = n * arc p := by
  change arccos (chord (ends n p)) = _
  rw [pt_cos]
  exact arccos_cos (mul_nonneg (Nat.cast_nonneg _) (arccos_nonneg _)) hn

end P23081.V3

