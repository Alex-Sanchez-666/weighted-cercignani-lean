import Recooling
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ρ η e H₀ S M C T A : ℝ}

lemma rare_balanced (hd : 0 < (d:ℝ)) (hr : 0 < ρ) (he : 0 < η) (ee : 0 ≤ e) :
    ∀ᶠ R : ℝ in atTop, Balanced d e R 0 (rare ρ η R) (recool d e R (rare ρ η R)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (d:ℝ),
    (rare_portion hr he).eventually (gt_mem_nhds zero_lt_one),
    (rare_heat hr he e).eventually (gt_mem_nhds hd),
    (recool_limit hd hr he e).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with R hR hs hm hh hu
  have hp := rare_pos ρ η R
  have hi : portion 0 (rare ρ η R) * d ≤ heat e R 0 (rare ρ η R) := by
    simp only [heat,portion,zero_add]
    have hx : (d:ℝ) ≤ R^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hx hp.le,mul_nonneg hp.le ee]
  obtain ⟨h₁,h₂⟩ := recool_identity hd hm hh hi
  exact ⟨hR,le_rfl,hp,hm,h₁,hu.le,h₂⟩

lemma rare_fees (hd : 0 < (d:ℝ)) (hr : 0 < ρ) (he : 0 < η)
    (ha : A < ρ) (h₀ : 0 < H₀) (ht : T < M) (e S C : ℝ) :
    ∀ᶠ R : ℝ in atTop, let p := rare ρ η R
      let t := recool d e R p
      d*log t + S*portion 0 p + heat e R 0 p ≤ H₀ ∧ t^d*T + C * rare (ρ-A) η R ≤ M := by
  have hc := recool_limit hd hr he e
  have hh := (((tendsto_const_nhds (x:=(d:ℝ))).mul (hc.log one_ne_zero)).add
    ((tendsto_const_nhds (x:=S)).mul (rare_portion hr he))).add (rare_heat hr he e)
  have hm := ((hc.pow d).mul (tendsto_const_nhds (x:=T))).add
    ((tendsto_const_nhds (x:=C)).mul (rare_vanish (sub_pos.mpr ha) he))
  simp only [Real.log_one,one_pow,mul_zero,one_mul,add_zero] at hh hm
  filter_upwards [hh.eventually (gt_mem_nhds h₀),hm.eventually (gt_mem_nhds ht)] with R hx hy
  exact ⟨hx.le,hy.le⟩

theorem HotSupply.gas {g : Vel d → ℝ} {n : ℕ} {a δ B K U : ℝ}
    (s : HotSupply g e n K U B η) (h : Room a η ρ δ B A)
    (hd : 2 ≤ d) (ha : 0 < a) (he : 0 < η) (h₀ : 0 < H₀)
    (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M) :
    ∀ᶠ R : ℝ in atTop, let p := rare ρ η R
      let t := recool d e R p
      Balanced d e R 0 p t ∧ ∀ u : Vel d, ‖u‖ = R → expGas H₀ a η M (trial g u 0 p t) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨T,hT,ht,hborder⟩ := ENNReal.lt_iff_exists_real_btwn.mp hM
  have hu : T < M := (ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.ofReal_pos.mp (lt_of_le_of_lt (zero_le _) hM))).mp hborder
  obtain ⟨C,_,hfee⟩ := s.moment_estimate h ha he hT ht.le
  have hr := (h.posA ha).trans h.less
  filter_upwards [rare_balanced hd' hr he s.pop.nonneg,
    rare_fees hd' hr he h.less h₀ hu e (massFee d (trialMax d K)) C] with R hb hf
  refine ⟨hb,?_⟩
  intro u hx
  exact ⟨hb.in_class s.pop hd h₀ hx s.data.bounded hf.1,
    (hfee hx hb).trans (ENNReal.ofReal_le_ofReal hf.2)⟩

end P23081.V3

