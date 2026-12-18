import HiddenLink
open MeasureTheory Set
namespace P23081
variable {N : ℕ} {d : ℝ} {A B : Set (GasTuple N)} {F G : GasTuple N → GasTuple N}

structure HiddenMatch (d : ℝ) (A B : Set (GasTuple N)) (F G : GasTuple N → GasTuple N) : Prop where
  source : MeasurableSet A
  target : MeasurableSet B
  forward : Measurable F
  backward : Measurable G
  left : ∀ x ∈ A, F x ∈ B ∧ G (F x) = x
  right : ∀ y ∈ B, G y ∈ A ∧ F (G y) = y
  path : ∀ x ∈ A, hiddenLink d x (F x)

theorem HiddenMatch.preserving (h : HiddenMatch d A B F G) (hd : 0 < d) :
    MeasurePreserving F (volume.restrict A) (volume.restrict B) := by
  refine ⟨h.forward,?_⟩
  ext E he
  rw [Measure.map_apply h.forward he,Measure.restrict_apply (h.forward he),Measure.restrict_apply he]
  apply le_antisymm
  · have hh := chartImageLe (undoList hd (N := N)) h.backward (he.inter h.target) (by
      intro y hy
      have hp := h.path _ (h.right y hy.2).1
      rw [(h.right y hy.2).2] at hp
      exact hp.chart hd)
    refine (measure_mono ?_).trans hh
    exact fun x hx => ⟨F x,⟨hx.1,(h.left x hx.2).1⟩,(h.left x hx.2).2⟩
  have hh := chartImageLe (forwardList hd (N := N)) h.forward ((h.forward he).inter h.source)
    (fun x hx => (h.path x hx.2).forward hd)
  refine (measure_mono ?_).trans hh
  intro y hy
  obtain ⟨ha,hr⟩ := h.right y hy.2
  exact ⟨G y,⟨show F (G y) ∈ E by rw [hr]; exact hy.1,ha⟩,hr⟩

theorem HiddenMatch.balance (h : HiddenMatch d A B F G) (hd : 0 < d)
    {f g : GasTuple N → ENNReal} (hg : Measurable g) (he : ∀ x ∈ A, g (F x) = f x) :
    (∫⁻ y in B, g y) = ∫⁻ x in A, f x := by
  rw [← (h.preserving hd).lintegral_comp hg]
  exact setLIntegral_congr_fun h.source he
end P23081
