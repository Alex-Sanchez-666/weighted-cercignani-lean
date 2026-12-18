import ProjectionGap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev Frame (d : ℕ) := Vel d × Radius × Dir d
abbrev Event (d : ℕ) := Phase d × Phase d
abbrev frames (d : ℕ) : Measure (Frame d) := volume.prod ((rays d).prod (surf d))

def scatter (x : Frame d) (σ : Dir d) : Event d :=
  (state x.1 x.2.1.val x.2.2, state x.1 x.2.1.val σ)

@[fun_prop] theorem scatter_cont : Continuous (uncurry (scatter (d:=d))) := by
  unfold uncurry scatter state; fun_prop
@[fun_prop] theorem scatter_right (x : Frame d) : Continuous (scatter x) := by
  unfold scatter; exact continuous_const.prodMk (state_cont_right _ _)

def move (b : Kernel) (L : ℝ) (x : Frame d) :=
  advance (b x.2.1.val) L x.2.1.val x.2.2

def pathEvents (d : ℕ) (b : Kernel) (L : ℝ) : Measure (Event d) :=
  (frames d).bind (fun x => (move b L x).map (scatter x))

variable {b : Kernel} {F : Event d → ℝ≥0∞}

theorem move_int_meas (hb : Measurable (uncurry b)) (L : ℝ) (hF : Measurable F) :
    Measurable (fun x : Frame d => ∫⁻ σ, F (scatter x σ) ∂move b L x) := by
  apply param_int (b:=fun x : Frame d => b x.2.1.val) (L:=fun _ => L)
    (r:=fun x => x.2.1.val) (k:=fun x => x.2.2) (F:=fun x σ => F (scatter x σ))
  · exact hb.comp (f:=fun z : Frame d × ℝ => (z.1.2.1.val,z.2)) (by fun_prop)
  · exact measurable_const
  · fun_prop
  · fun_prop
  · exact hF.comp scatter_cont.measurable

theorem move_map_meas (hb : Measurable (uncurry b)) (L : ℝ) :
    Measurable (fun x : Frame d => (move b L x).map (scatter x)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have h := move_int_meas hb L (F:=s.indicator (fun _ => 1)) (measurable_const.indicator hs)
  convert h using 1
  funext x
  rw [Measure.map_apply (scatter_right x).measurable hs]
  change _ = ∫⁻ σ, (scatter x ⁻¹' s).indicator (fun _ => 1) σ ∂move b L x
  rw [lintegral_indicator ((scatter_right x).measurable hs),setLIntegral_one]

theorem pathEvents_int (hb : Measurable (uncurry b)) (L : ℝ) (hF : Measurable F) :
    (∫⁻ z, F z ∂pathEvents d b L) =
    ∫⁻ v, ∫⁻ r, avgAdvance (b r.val) L r.val
      (fun p => F (state v r.val p.1, state v r.val p.2)) ∂rays d := by
  unfold pathEvents
  rw [Measure.lintegral_bind (move_map_meas hb L).aemeasurable hF.aemeasurable]
  simp_rw [fun x : Frame d => lintegral_map (μ:=move b L x) hF (scatter_right x).measurable]
  rw [lintegral_prod _ (move_int_meas hb L hF).aemeasurable]
  apply lintegral_congr; intro v
  exact lintegral_prod _ ((move_int_meas hb L hF).comp
    (measurable_const.prodMk measurable_id)).aemeasurable

theorem pathEvents_mono (hb : Measurable (uncurry b)) (L : ℝ)
    {G : Event d → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ v : Vel d, ∀ r : Radius, ∀ k : Dir d,
      ∀ᵐ σ ∂advance (b r.val) L r.val k,
      F (state v r.val k, state v r.val σ) ≤ G (state v r.val k, state v r.val σ)) :
    (∫⁻ z, F z ∂pathEvents d b L) ≤ ∫⁻ z, G z ∂pathEvents d b L := by
  rw [pathEvents_int hb L hF,pathEvents_int hb L hG]
  exact lintegral_mono fun v => lintegral_mono fun r =>
    lintegral_mono fun k => lintegral_mono_ae (h v r k)

end P23081.V3

