import AlmostGlobal
open MeasureTheory Set Filter
namespace P23081
variable {N : ℕ} {d t : ℝ} {x v w : Fin N → R3} {S : Set (GasTuple N)}

def preRays (d : ℝ) (S : Set (GasTuple N)) : ℕ → Set (GasTuple N)
  | 0 => S
  | k+1 => ⋃ i : Fin N, ⋃ j : Fin N, undoHit d i j '' (preRays d S k ∩ {z | transverse d i j z})

theorem preRaysNull (hs : sample volume N S = 0) (d : ℝ) (k : ℕ) :
    sample volume N (preRays d S k) = 0 := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [preRays]
    exact measure_iUnion_null fun i => measure_iUnion_null fun j => undoNull ih d i j

theorem RegularPath.pullback {s : ℝ} {y : Fin N → R3} (h : RegularPath d s x v t y w)
    (hd : 0 < d) (he : ∃ k, intercept t y w ∈ preRays d S k) :
    ∃ k, intercept s x v ∈ preRays d S k := by
  induction h with
  | flight => rwa [interceptDrift] at he
  | @hit t x v w i j n hb =>
    obtain ⟨k,hk⟩ := he
    refine ⟨k+1,?_⟩
    rw [preRays]
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,_,⟨hk,(hb.exit hd t).1⟩,hb.undo hd t⟩⟩
  | trans _ _ ha hb => exact ha (hb he)

theorem rayAvoidAE (hs : sample volume N S = 0) (hd : 0 < d) :
    ∀ᵐ z ∂sample (volume : Measure GasState) N, ∀ t y w,
      RegularPath d 0 (fun k => (z k).1) (fun k => (z k).2) t y w → intercept t y w ∉ S := by
  have hu : sample volume N (⋃ k, preRays d S k) = 0 := measure_iUnion_null (preRaysNull hs d)
  have ha : ∀ᵐ z ∂sample volume N, z ∉ ⋃ k, preRays d S k := by rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using hu
  filter_upwards [ha] with z hz
  intro t y w h hy
  obtain ⟨k,hk⟩ := h.pullback (S := S) hd ⟨0,hy⟩
  have he : intercept 0 (fun k => (z k).1) (fun k => (z k).2) = z := by
    funext k; simp [intercept]
  rw [he] at hk
  exact hz (mem_iUnion.mpr ⟨k,hk⟩)
end P23081
