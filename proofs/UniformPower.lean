import PhysicalPower
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}
open Metric
variable {z : ℝ}

open scoped Topology

theorem uniformPower (hp : GasProfile h) :
    ∃ U δ : ℝ, U ∈ Ioc 0 treeWindow ∧ 0 < δ ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ T ∈ Ioc 0 U, ∀ e ∈ Ioc 0 δ, ∀ A B f,
        CloudWindow h T e A B f → PhysicalPower f T d := by
  obtain ⟨a,l,U,ha,hm,hl,hu,hr⟩ := powerParameters
  have hh := perturbClass (by norm_num : (0:ℝ) < 1/2) (by norm_num) hl.1 hp.smooth hp.compact
  obtain ⟨r,hr0,hs⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨U,r/2,⟨hu.1,hu.2.trans windowShort⟩,by positivity,?_⟩
  filter_upwards [diameterRoom l ha.1] with d hd
  intro T hT e he A B f hw
  have hball : e ∈ ball (0:ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1]
    linarith [he.2]
  have hc : RatioClass (1/2) l (perturb h e) := hs hball
  exact hw.physicalPower hp (fun v => (hc.bounds v).2) (hT.2.trans hu.2) ⟨hl.1.le,hl.2⟩
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hT.2 spatialSlopePos.le)).trans hr)
    ha hm hd.1 hd.2.1 hd.2.2

theorem cloudPowerExists (hp : GasProfile h) :
    ∃ U δ A B : ℝ, U ∈ Ioc 0 treeWindow ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧
      ∀ T ∈ Ioc 0 U, ∀ e ∈ Ioc 0 δ, ∃ f, CloudWindow h T e A B f ∧
        ∀ᶠ d : ℝ in 𝓝[>] 0, PhysicalPower f T d := by
  obtain ⟨U,δ,A,B,hU,hδ,hA,hB,hw⟩ := cloudWindowExists hp
  obtain ⟨V,r,hV,hr,hp'⟩ := uniformPower hp
  refine ⟨min U V,min δ r,A,B,⟨lt_min hU hV.1,(min_le_right _ _).trans hV.2⟩,
    lt_min hδ hr,hA,hB,?_⟩
  intro T hT e he
  obtain ⟨f,hf⟩ := hw T ⟨hT.1,(le_min_iff.mp hT.2).1⟩ e ⟨he.1,(le_min_iff.mp he.2).1⟩
  exact ⟨f,hf,hp'.mono fun d hd => hd T ⟨hT.1,(le_min_iff.mp hT.2).2⟩ e
    ⟨he.1,(le_min_iff.mp he.2).2⟩ A B f hf⟩
end P23081
