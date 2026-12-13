import SweepImage
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d : ℝ}

noncomputable def readLine (z : GasTuple N) (u : ℝ) : GasTuple N :=
  fun k => ((z k).1 + u • (z k).2,-(z k).2)

theorem readPreserving (N : ℕ) (u : ℝ) :
    MeasurePreserving (fun z : GasTuple N => readLine z u) volume volume := by
  have hn : MeasurePreserving (fun x : R3 => -x) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have hp := ((MeasurePreserving.id (volume : Measure R3)).prod hn).comp (travelPreserving 0 u)
  have he : (fun z : GasTuple N => readLine z u) =
      fun z k => (Prod.map id (fun x : R3 => -x)) (travel 0 u (z k)) := by
    funext z k; simp [readLine,travel,back]
  rw [he]
  exact measurePreserving_pi (fun _ : Fin N => volume) (fun _ => volume)
    (f := fun _ => Prod.map id (fun x : R3 => -x) ∘ travel 0 u) (fun _ => hp)

theorem readAlmost {P : GasTuple N → Prop} (hp : ∀ᵐ z, P z) :
    ∀ᵐ z : GasTuple N, ∀ᵐ u : ℝ, P (readLine z u) := by
  let S := {z | ¬ P z}
  let E := toMeasurable volume S
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hh : ∀ᵐ z : GasTuple N, z ∉ E := by
    rw [ae_iff]
    simp only [not_not,setOf_mem_eq,E,measure_toMeasurable]
    exact ae_iff.mp hp
  have hm : Measurable (fun z : ℝ × GasTuple N => readLine z.2 z.1) := by
    unfold readLine; fun_prop
  have hu : ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure (GasTuple N)),
      readLine p.2 p.1 ∉ E :=
    (Measure.ae_prod_iff_ae_ae (hm hE.compl)).mpr
      (Eventually.of_forall fun u => (readPreserving N u).quasiMeasurePreserving.ae hh)
  have ha := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu)
  exact ha.mono fun z hz => hz.mono fun u h => by
    by_contra hn
    exact h (subset_toMeasurable volume S hn)

def lineBad (d : ℝ) (P : GasTuple N → Prop) :=
  ⋃ k, preRays d {z | ¬ ∀ᵐ u : ℝ, P (readLine z u)} k

theorem lineBadNull {P : GasTuple N → Prop} (hp : ∀ᵐ z, P z) (d : ℝ) :
    volume (lineBad d P) = 0 :=
  measure_iUnion_null (preRaysNull (ae_iff.mp (readAlmost hp)) d)

theorem lineBadTransfer {P : GasTuple N → Prop} {s t : ℝ} {x v y w : Fin N → R3}
    (h : RegularPath d s x v t y w) (hd : 0 < d) (T : ℝ)
    (ha : intercept (T-t) y (-w) ∉ lineBad d P) :
    intercept (T-s) x (-v) ∉ lineBad d P := by
  intro hh
  exact ha (mem_iUnion.mpr ((h.reverse T).pullback hd (mem_iUnion.mp hh)))

theorem lineGoodFlight {P : GasTuple N → Prop} {s T : ℝ} {x v : Fin N → R3}
    (ha : intercept (T-s) x (-v) ∉ lineBad d P) :
    ∀ᵐ r : ℝ, P (zipPhase N (drift x v (r-s),v)) := by
  have hh : ∀ᵐ u : ℝ, P (readLine (intercept (T-s) x (-v)) u) := by
    by_contra hn
    exact ha (mem_iUnion.mpr ⟨0,hn⟩)
  have hn : MeasurePreserving (fun r : ℝ => -r) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  filter_upwards [((measurePreserving_add_left volume T).comp hn).quasiMeasurePreserving.ae hh] with r hr
  have he : zipPhase N (drift x v (r-s),v) =
      readLine (intercept (T-s) x (-v)) (T + -r) := by
    funext k; apply Prod.ext
    · simp only [zipPhase,drift,readLine,intercept,Pi.neg_apply]; module
    simp [zipPhase,readLine,intercept]
  rw [he]; exact hr
end P23081
