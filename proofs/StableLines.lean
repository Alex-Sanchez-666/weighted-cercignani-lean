import SelectedTrack
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ}

theorem preRaysFamily {P : GasTuple s → Prop} {Q : ℕ → GasTuple s → Prop}
    (h : ∀ z, (∀ k, Q k z) → P z) (d : ℝ) (m : ℕ) (z : GasTuple s)
    (hz : z ∈ preRays d {x | ¬ ∀ᵐ u : ℝ, P (readLine x u)} m) :
    ∃ k, z ∈ preRays d {x | ¬ ∀ᵐ u : ℝ, Q k (readLine x u)} m := by
  induction m generalizing z with
  | zero =>
    by_contra hn
    apply hz
    have hh (k : ℕ) : ∀ᵐ u : ℝ, Q k (readLine z u) := by
      by_contra he
      exact hn ⟨k,he⟩
    exact (ae_all_iff.mpr hh).mono fun u hu => h _ hu
  | succ m ih =>
    rw [preRays] at hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    obtain ⟨y,⟨hy,ht⟩,rfl⟩ := hj
    obtain ⟨k,hk⟩ := ih y hy
    exact ⟨k,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,y,⟨hk,ht⟩,rfl⟩⟩⟩

def childLift (d : ℝ) (S : Set (GasTuple (s+1))) (x : GasTuple s) :=
  ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ v : R3,
    Fin.cons (α := fun _ => GasState) (v,w) x ∉ sweepImage d S i

def historyBad (d : ℝ) : ℕ → (s : ℕ) → Set (GasTuple s)
  | 0,s => {z | ¬ RegularRay d z}
  | k+1,s => lineBad d (childLift d (historyBad d k (s+1)))

def allBad (d : ℝ) (s : ℕ) := ⋃ k, historyBad d k s

theorem historyNull (hd : 0 < d) (k s : ℕ) : volume (historyBad d k s) = 0 := by
  induction k generalizing s with
  | zero => exact ae_iff.mp (regularRayAE hd s)
  | succ k ih =>
    rw [historyBad]
    exact lineBadNull (ae_all_iff.mpr (fun i => sweepImageAE (ih (s+1)) d i)) d

theorem allBadNull (hd : 0 < d) (s : ℕ) : volume (allBad d s) = 0 :=
  measure_iUnion_null fun k => historyNull hd k s

theorem stableLine {z : GasTuple s} (hz : z ∉ allBad d s) :
    z ∉ lineBad d (childLift d (allBad d (s+1))) := by
  intro hh
  obtain ⟨m,hm⟩ := mem_iUnion.mp hh
  have hu (x : GasTuple s) (hx : ∀ k, childLift d (historyBad d k (s+1)) x) :
      childLift d (allBad d (s+1)) x := by
    intro i
    filter_upwards [ae_all_iff.mpr (fun k => hx k i)] with w hw
    filter_upwards [ae_all_iff.mpr hw] with v hv
    intro ha
    obtain ⟨b,y,⟨hy,ht⟩,he⟩ := mem_iUnion.mp ha
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    exact hv k (mem_iUnion.mpr ⟨b,y,⟨hk,ht⟩,he⟩)
  obtain ⟨k,hk⟩ := preRaysFamily hu d m z hm
  exact hz (mem_iUnion.mpr ⟨k+1,mem_iUnion.mpr ⟨m,hk⟩⟩)
end P23081
