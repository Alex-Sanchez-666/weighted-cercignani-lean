import HeatAnnulus
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
open Metric

abbrev HeatParams := ℝ × ℝ × ℝ

def heatStage (p : HeatParams) (x : Vel d) :=
  (1-p.1)*cool p.2.2 x + p.1*cool p.2.1 x

def stageAt (α : ℝ → ℝ) (R : ℝ) : HeatParams := (α R,R⁻¹,heatScale (α R) R)
def finalScale (ε : ℝ) := (√(1-ε))⁻¹
def finalStage (ε : ℝ) : HeatParams := (0,0,finalScale ε)

variable {α : ℝ → ℝ} {ε : ℝ}

lemma heat_stage_cont : Continuous (uncurry (heatStage (d:=d))) := by
  unfold uncurry heatStage cool; fun_prop

lemma HeatPath.stages (h : HeatPath α ε) :
    Tendsto (stageAt α) atTop (𝓝 (finalStage ε)) := by
  have hv : 0 < 1-ε := by linarith [h.range.2]
  exact h.vanish.prodMk_nhds (tendsto_inv_atTop_zero.prodMk_nhds
    (h.temperature.sqrt.inv₀ (Real.sqrt_pos.mpr hv).ne'))

theorem HeatPath.uniform (h : HeatPath α ε)
    {G : HeatParams → Vel d → ℝ} (hc : Continuous (uncurry G)) (s : ℝ) :
    TendstoUniformlyOn (fun R => G (stageAt α R)) (G (finalStage ε))
      atTop (closedBall 0 s) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let U := {p : HeatParams × Vel d | dist (G (finalStage ε) p.2) (G p.1 p.2) < δ}
  have hu : IsOpen U := isOpen_lt
    ((hc.comp (continuous_const.prodMk continuous_snd)).dist hc) continuous_const
  have hh : ({finalStage ε} : Set HeatParams) ×ˢ closedBall (0:Vel d) s ⊆ U := by
    rintro ⟨p,x⟩ ⟨hp,_⟩
    change p = finalStage ε at hp
    subst p; simpa [U] using hδ
  obtain ⟨A,B,hA,_,ha,hb,hab⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) hu hh
  filter_upwards [h.stages.eventually (hA.mem_nhds (ha (mem_singleton _)))] with R hr
  exact fun x hx => hab (show (stageAt α R,x) ∈ A ×ˢ B from ⟨hr,hb hx⟩)

theorem HeatPath.on_ball (h : HeatPath α ε) (s : ℝ) :
    TendstoUniformlyOn (fun R => heatTest (d:=d) (α R) R) (cool (finalScale ε))
      atTop (closedBall 0 s) := by
  have hh := h.uniform (G:=heatStage (d:=d)) heat_stage_cont s
  have he : heatStage (d:=d) (finalStage ε) = cool (finalScale ε) := by
    ext x; simp [heatStage,finalStage]
  rw [he] at hh
  exact hh
end P23081.V3

