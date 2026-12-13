import KineticBalance
import Mathlib.Analysis.SpecialFunctions.PolarCoord
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def cart3 (p : ℝ × ℝ × ℝ) : R3 := WithLp.toLp 2 ![p.1,p.2.1,p.2.2]

theorem cart3Preserving : MeasurePreserving cart3 volume volume := by
  let F := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let G := (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hf : MeasurePreserving F volume volume := volume_preserving_piFinSuccAbove _ _
  have hg : MeasurePreserving G volume volume := volume_preserving_finTwoArrow _
  have ht := (MeasurePreserving.id (volume : Measure ℝ)).prod (hg.symm G)
  have hh := (PiLp.volume_preserving_toLp (Fin 3)).comp ((hf.symm F).comp ht)
  have he : cart3 = WithLp.toLp 2 ∘ F.symm ∘ Prod.map id G.symm := by
    funext p
    apply congrArg (WithLp.toLp 2)
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact hh

theorem flatPolar {F : ℝ × ℝ → ENNReal} (hm : Measurable F) :
    (∫⁻ p, F p) = ∫⁻ r in Ioi (0:ℝ), ∫⁻ a in Ioo (-π) π,
      ENNReal.ofReal r * F (r*cos a,r*sin a) := by
  rw [← lintegral_comp_polarCoord_symm]
  change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * F (p.1*cos p.2,p.1*sin p.2)
    ∂((volume : Measure ℝ).prod volume).restrict (Ioi 0 ×ˢ Ioo (-π) π)) = _
  rw [← Measure.prod_restrict,lintegral_prod _ (by fun_prop)]

theorem azimuthShift {F : ℝ → ENNReal} (hm : Measurable F) :
    (∫⁻ a in Ioo (-π) π, F (π+a)) = ∫⁻ a in Ioc 0 (2*π), F a := by
  have he : (fun a : ℝ => π+a) ⁻¹' Ioo 0 (2*π) = Ioo (-π) π := by
    ext a
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hh := setLIntegral_map (μ := volume) (g := fun a : ℝ => π+a) measurableSet_Ioo hm
    (by fun_prop) (s := Ioo 0 (2*π))
  rw [he,(measurePreserving_add_left volume π).map_eq,Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hh
  exact hh.symm
end P23081
