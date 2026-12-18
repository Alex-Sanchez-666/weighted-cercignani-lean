import ApproxMesh
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {u : ℕ → Vel d → ℝ} {s : ℕ → ℝ}

lemma Mesh.cauchy_cost (h : Mesh u s) (hu : ∀ n, SqInt (u n))
    (ht : Tight2 u) (hb : BallCauchy u s) :
    Tendsto (fun i : ℕ × ℕ => sqCost (u i.1-u i.2)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  have he' := ENNReal.half_pos he.ne'
  have hδ := ENNReal.half_pos he'.ne'
  obtain ⟨R,_,hR⟩ := ht.pairs hu he'
  obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp tol_lim _ hδ).exists
  obtain ⟨a,ha,ha'⟩ := small_real (volBall_fin d R) hδ
  obtain ⟨hs,e,he,hh⟩ := h k
  filter_upwards [hR,hh,hb.cover hu hs R ha] with i hi₁ hi₂ hi₃
  rw [mass_split _ R]
  have hm := (bulk_bound ((hu i.1).sub (hu i.2)) hs ha hi₂ hi₃).trans
    ((add_le_add (he.trans hk) ha').trans (ENNReal.add_halves _).le)
  exact (add_le_add hm hi₁).trans (ENNReal.add_halves _).le

lemma tendsto_mass2 {E ι : Type*} [MeasureSpace E] {l : Filter ι} {f : ι → E → ℝ}
    (hf : ∀ i, SqInt (f i)) (h : Tendsto (fun i => sqCost (f i)) l (𝓝 0)) :
    Tendsto (fun i => mass2 (f i)) l (𝓝 0) := by
  have he := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp h
  simpa only [comp_def,fun i => (hf i).cost,ENNReal.toReal_ofReal (mass2_nn _),ENNReal.toReal_zero] using he

lemma Mesh.cauchy (h : Mesh u s) (hu : ∀ n, SqInt (u n))
    (ht : Tight2 u) (hb : BallCauchy u s) :
    CauchySeq (fun n => (hu n).vec) := by
  have hh := tendsto_mass2 (f:=fun i : ℕ × ℕ => u i.1-u i.2)
    (fun i => (hu i.1).sub (hu i.2)) (h.cauchy_cost hu ht hb)
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have he := hh.sqrt
  simpa only [← fun m n => (hu m).dist_sq (hu n),sqrt_sq dist_nonneg,Real.sqrt_zero] using he

end P23081.V3

