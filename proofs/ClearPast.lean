import TubeClear
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}
def ClearPair (d η t : ℝ) (z u : GasState) :=
  η ≤ ‖z.2-u.2‖ ∧ ∀ b ∈ Ioc 0 t, d < ‖z.1-u.1-b • (z.2-u.2)‖

def ClearPast (d η t : ℝ) (x : GasTuple s) :=
  ∀ i j, i ≠ j → ClearPair d η t (x i) (x j)

theorem ClearPair.symm {z u : GasState} (h : ClearPair d η t z u) : ClearPair d η t u z := by
  refine ⟨by rw [norm_sub_rev]; exact h.1,fun b hb => ?_⟩
  rw [show u.1-z.1-b • (u.2-z.2) = -(z.1-u.1-b • (z.2-u.2)) by module,norm_neg]
  exact h.2 b hb

theorem ClearPast.separated (h : ClearPast d η t x) : SpeedSeparated η x :=
  fun i j hij => (h i j hij).1

theorem ClearPast.permit (h : ClearPast d η t x) (hr : r ∈ Ico 0 t) :
    freeTrack t x r ∈ permitted d s := by
  intro i j hij
  change d < ‖back t r (x i).1 (x i).2 - back t r (x j).1 (x j).2‖
  unfold back
  rw [show (x i).1 - (t-r) • (x i).2 - ((x j).1 - (t-r) • (x j).2) =
    (x i).1-(x j).1-(t-r) • ((x i).2-(x j).2) by module]
  exact (h i j hij).2 _ ⟨by linarith [hr.2],by linarith [hr.1]⟩

theorem ClearPast.segment (h : ClearPast d η t x) : FreeSegment d t x :=
  fun _ hr => h.permit ⟨hr.1.le,hr.2⟩

theorem ClearPast.free (h : ClearPast d η t x) (hr : r ∈ Icc 0 t) :
    ClearPast d η r (freeTrack t x r) := by
  intro i j hij
  refine ⟨(h i j hij).1,fun b hb => ?_⟩
  simp only [freeTrack,back]
  rw [show (x i).1-(t-r) • (x i).2-((x j).1-(t-r) • (x j).2)-b • ((x i).2-(x j).2) =
    (x i).1-(x j).1-(t-r+b) • ((x i).2-(x j).2) by module]
  exact (h i j hij).2 _ ⟨by linarith [hr.2,hb.1],by linarith [hb.2]⟩

theorem pairFromLine {z u : GasState} {V : ℝ} (hη : 0 < η)
    (hq : ρ ≤ ‖z.1-u.1‖) (hv : ‖z.2-u.2‖ ≤ V) (hs : d*V < (ρ-d)*η)
    (hl : OffLine η (z.1-u.1) (z.2-u.2)) : ClearPair d η t z u :=
  ⟨hl.speed,fun _ hb => hl.clear hv hη hb.1 hq hs⟩

theorem pairAtBirth (hη : 0 < η) (hn : ‖n‖ = 1) (h : η ≤ |inner ℝ (v-w) n|)
    (z : R3) (d t : ℝ) :
    ClearPair d η t (z,v-backwardKick v w n) (z-d • n,w+backwardKick v w n) := by
  have hh := kickNormal v w hn
  constructor
  · have hl := abs_real_inner_le_norm (v-backwardKick v w n-(w+backwardKick v w n)) n
    rw [hh,abs_neg,abs_abs,hn,mul_one] at hl
    exact h.trans hl
  intro b hb
  simp only [sub_sub_cancel]
  exact impactAway hn (by linarith) hb.1
end P23081
