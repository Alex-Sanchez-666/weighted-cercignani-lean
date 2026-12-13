import CodeMeasurable
open MeasureTheory Real Set Filter
namespace P23081
noncomputable section
variable {N : ℕ}

def CodeFor (d : ℝ) (p : Sector N × ℝ) (l : FlightCode N) :=
  p.1.1 ∈ allowed d N ∧ ValidCode d p.2 0 p.1.1 p.1.2 l

def CodeChoice (d : ℝ) (H : Sector N × ℝ → Sector N) : Prop :=
  Measurable H ∧
  (∀ p, (∃ l, CodeFor d p l) → ∃ l, CodeFor d p l ∧ H p = runCode d p.2 0 p.1.1 p.1.2 l) ∧
  ∀ p, (¬ ∃ l, CodeFor d p l) → H p = p.1

theorem sectorChoice (d : ℝ) (N : ℕ) : ∃ H : Sector N × ℝ → Sector N, CodeChoice d H := by
  have hm (l : FlightCode N) := codeMeas d (T := fun p : Sector N × ℝ => p.2) measurable_snd
    (s := fun _ => 0) measurable_const (x := fun p => p.1.1) measurable_fst.fst
    (v := fun p => p.1.2) measurable_fst.snd l
  exact selectMeas (CodeFor d) (fun p => runCode d p.2 0 p.1.1 p.1.2) Prod.fst
    (fun l => Measurable.and (measurableSet_setOf.mp (measurable_fst.fst (allowedMeas d N))) (hm l).1)
    (fun l => (hm l).2) measurable_fst

def sectorEvolve (d : ℝ) (N : ℕ) := Classical.choose (sectorChoice d N)
theorem sectorSpec (d : ℝ) (N : ℕ) : CodeChoice d (sectorEvolve d N) :=
  Classical.choose_spec (sectorChoice d N)

def evolve (d : ℝ) (z : Cloud) (t : ℝ) : Cloud := ⟨z.1,sectorEvolve d z.1 (z.2,t)⟩

theorem evolveMeas (d : ℝ) : Measurable (Function.uncurry (evolve d)) := by
  intro S hs
  let g := fun n => Prod.map (Sigma.mk n : Sector n → Cloud) (id : ℝ → ℝ)
  let E := Function.uncurry (evolve d) ⁻¹' S
  have he : E = ⋃ n, g n '' (g n ⁻¹' E) := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨p.1.1,(p.1.2,p.2),hp,rfl⟩
    intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    exact image_preimage_subset _ _ hn
  change MeasurableSet E
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply ((sectorEmbedding n).prodMap MeasurableEmbedding.id).measurableSet_image'
  exact ((sectorMeas n).comp (sectorSpec d n).1) hs

theorem evolveAt (d t : ℝ) : Measurable (fun z => evolve d z t) :=
  (evolveMeas d).comp (measurable_id.prodMk measurable_const)

theorem evolveOutside {d : ℝ} {z : Cloud} (hz : z ∉ noOverlap d) (t : ℝ) :
    evolve d z t = z := by
  have he := (sectorSpec d z.1).2.2 (z.2,t) (by rintro ⟨l,h,_⟩; exact hz h)
  exact congrArg (Sigma.mk z.1) he

theorem ValidCode.duration {d T s : ℝ} {x v : Fin N → R3} {l : FlightCode N}
    (h : ValidCode d T s x v l) : s < T := by
  induction l generalizing s x v with
  | nil => rw [ValidCode] at h; exact h.1
  | cons p l ih => rw [ValidCode] at h; exact h.1.1.trans (ih h.2.2)

theorem evolveZero (d : ℝ) (z : Cloud) : evolve d z 0 = z := by
  have he := (sectorSpec d z.1).2.2 (z.2,0) (by
    rintro ⟨l,_,h⟩; exact lt_irrefl (0:ℝ) h.duration)
  exact congrArg (Sigma.mk z.1) he
end
end P23081
