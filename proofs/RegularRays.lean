import SmoothUndo
open MeasureTheory Set Filter
namespace P23081
variable {N : ℕ} {d t : ℝ} {x v w : Fin N → R3} {i j : Fin N} {n : R3}

def badRay (d : ℝ) (N : ℕ) : ℕ → Set (GasTuple N)
  | 0 => {z | ¬ CleanRay d (packSector N z)}
  | k+1 => ⋃ i : Fin N, ⋃ j : Fin N, undoHit d i j '' (badRay d N k ∩ {z | transverse d i j z})

def RegularRay (d : ℝ) (z : GasTuple N) := ∀ k, z ∉ badRay d N k

theorem badRayNull (hd : 0 < d) (N k : ℕ) : sample volume N (badRay d N k) = 0 := by
  induction k with
  | zero =>
    have hh : ∀ᵐ z ∂sample volume N, CleanRay d (packSector N z) := genericFlight hd N
    exact ae_iff.mp hh
  | succ k ih =>
    rw [badRay]
    exact measure_iUnion_null fun i => measure_iUnion_null fun j => undoNull ih d i j

theorem regularRayAE (hd : 0 < d) (N : ℕ) :
    ∀ᵐ z ∂sample volume N, RegularRay d z := by
  unfold RegularRay
  apply ae_all_iff.mpr
  intro k
  rw [ae_iff]
  simpa using badRayNull hd N k

theorem BinaryHit.transfer (h : BinaryHit d x v w i j n) (hd : 0 < d)
    (hr : RegularRay d (intercept t x v)) : RegularRay d (intercept t x w) := by
  intro k hk
  apply hr (k+1)
  rw [badRay]
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,_,⟨hk,(h.exit hd t).1⟩,h.undo hd t⟩⟩

theorem interceptDrift (x v : Fin N → R3) (s t : ℝ) :
    intercept t (drift x v (t-s)) v = intercept s x v := by
  funext k; apply Prod.ext
  · simp only [intercept,drift]; module
  rfl

theorem RegularPath.transfer {s : ℝ} {y : Fin N → R3} (h : RegularPath d s x v t y w)
    (hd : 0 < d) (hr : RegularRay d (intercept s x v)) : RegularRay d (intercept t y w) := by
  induction h with
  | flight => rwa [interceptDrift]
  | hit hb => exact hb.transfer hd hr
  | trans _ _ ha hb => exact hb (ha hr)

theorem RegularRay.nonsingular (hr : RegularRay d (intercept t x v)) :
    ¬ SingularContact d x v := by
  have hh : CleanRay d (packSector N (intercept t x v)) := not_not.mp (hr 0)
  have he : drift (fun k => x k-t • v k) v t = x := by
    funext k; simp [drift]
  have ht := hh t
  change ¬ SingularContact d (drift (fun k => x k-t • v k) v t) v at ht
  rwa [he] at ht
end P23081
