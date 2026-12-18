import DeepSampling
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

theorem traceChoice (d : ℝ) (s : ℕ) :
    ∃ H : Sector s × ℝ → Sector s, Measurable H ∧ ∀ p, (∃ l, backwardValid d p l) →
      ∃ l, backwardValid d p l ∧ H p = runCode d p.2 0 p.1.1 (-p.1.2) l := by
  have hm (l : FlightCode s) := codeMeas d (T := fun p : Sector s × ℝ => p.2) measurable_snd
    (s := fun _ => 0) measurable_const (x := fun p => p.1.1) measurable_fst.fst
    (v := fun p => -p.1.2) measurable_fst.snd.neg l
  obtain ⟨H,hH,hyes,_⟩ := selectMeas (backwardValid (N := s) d)
    (fun p l => runCode d p.2 0 p.1.1 (-p.1.2) l) Prod.fst
    (fun l => (hm l).1) (fun l => (hm l).2) measurable_fst
  exact ⟨H,hH,hyes⟩

noncomputable def traceBack (d t : ℝ) (x : GasTuple s) : GasTuple s :=
  let z := (traceChoice d s).choose ((packSector s x).2,t)
  zipPhase s (z.1,-z.2)

theorem traceBackMeas {α : Type*} [MeasurableSpace α] (d : ℝ)
    {a : α → ℝ} {z : α → GasTuple s} (ha : Measurable a) (hz : Measurable z) :
    Measurable (fun p => traceBack d (a p) (z p)) := by
  have hm := (traceChoice d s).choose_spec.1.comp (((unpackMeas s).comp hz).prodMk ha)
  exact (zipMeas s).comp (hm.fst.prodMk hm.snd.neg)

theorem traceBackRoute {y : GasTuple s} (hd : 0 < d) (hr : phaseRoute d r y t x) :
    traceBack d (t-r) x = y := by
  have hh := Route.reverse hr t
  rw [sub_self] at hh
  obtain ⟨l,hl,he⟩ := hh.encode hd
  obtain ⟨m,hm,hz⟩ := (traceChoice d s).choose_spec.2 ((packSector s x).2,t-r) ⟨l,hl⟩
  have hq : (traceChoice d s).choose ((packSector s x).2,t-r) = (phasePos y,-phaseVel y) :=
    hz.trans ((ValidCode.sameEnd hm hl hd).trans he)
  unfold traceBack
  rw [hq]
  simp only [neg_neg]
  rfl
end P23081
