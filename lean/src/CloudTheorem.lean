import BudgetLower
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem pairErrorSmall {A B g : ℝ} (ha : 0 < A) (hb : 0 < B) (hg : 0 < g) :
    ∃ r : ℝ, 0 < r ∧ ∀ T e : ℝ, T ≤ r → e ≤ r → 2*pairError A B T e ≤ g := by
  have hc : Continuous (fun u => 2*pairError A B u u) := by unfold pairError; fun_prop
  have ht : Tendsto (fun u => 2*pairError A B u u) (𝓝[>] 0) (𝓝 0) := by
    simpa [pairError] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨r,hr,hu⟩ := ((eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds hg)))).exists
  refine ⟨r,hr,fun T e hT he => le_trans ?_ hu.le⟩
  have := gasRadiusPos
  unfold pairError
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hT)
    (by positivity)) (mul_le_mul_of_nonneg_left he (sq_nonneg _))) (by norm_num)

theorem cloudTwoSided {h : R3 → ℝ} (hp : GasProfile h) :
    ∃ U δ A B c C : ℝ, 0 < U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < c ∧ 0 < C ∧
    ∀ T ∈ Ioc 0 U, ∀ e ∈ Ioc 0 δ, ∃ f, CloudWindow h T e A B f ∧
      (∀ g, GasMild h e T g → ∀ t ∈ Icc 0 T, ∀ x v, f t x v = g t x v) ∧
      (∀ t ∈ Icc 0 T, gasProduction f t ∈ Icc (c*e^2) (C*e^2)) ∧
      gasBudget f T ∈ Icc (T*c*e^2) (T*C*e^2) := by
  obtain ⟨U,δ,A,B,hU,hδ,hA,hB,hw⟩ := cloudWindowExists hp
  obtain ⟨S,R,d,hS⟩ := gasRegionExists hp
  obtain ⟨r,hr,hsmall⟩ := pairErrorSmall hA hB (jumpGapPos R hS.gap)
  refine ⟨min U r,min δ r,A,B,regionRate S R d,|budgetRate A|+1,
    by positivity,by positivity,hA,hB,hS.ratePos,by positivity,fun T ht e he => ?_⟩
  obtain ⟨hu,ht'⟩ := le_min_iff.mp ht.2
  obtain ⟨hv,he'⟩ := le_min_iff.mp he.2
  obtain ⟨f,hf⟩ := hw T ⟨ht.1,hu⟩ e ⟨he.1,hv⟩
  have hs := hsmall T e ht' he'
  have hc : budgetRate A ≤ |budgetRate A|+1 := by linarith [le_abs_self (budgetRate A)]
  refine ⟨f,hf,fun _ hg => hf.mild.unique hf.time hg,fun t hy =>
    ⟨productionLower hf hS he.1 hA hB hs hy,(hf.productionBound hy).2.2.trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩,
      budgetLower hf hS he.1 hA hB hs,hf.budgetBound.2.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc ht.1.le) (sq_nonneg _)

theorem cloudTheorem {h : R3 → ℝ} (hp : GasProfile h) :
    ∃ T δ c C K L : ℝ, 0 < T ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧ 0 < L ∧
    ∀ e ∈ Ioc 0 δ, ∃ f, GasMild h e T f ∧
      gasBudget f T ∈ Icc (c*e^2) (C*e^2) ∧
      ∀ t ∈ Icc 0 T,
        (∀ a, a = slowScore ∨ a = fastScore → signal (f t) t a ∈ Icc (1/2*e) (3/2*e)) ∧
        ∀ q : ℝ, q = -1 ∨ q = 1 →
          let a := fun v => speed v^q
          |movingEntropy f t a - signal (f t) t a| ≤ K*e^2 ∧
          |movingEntropy f t a - e| ≤ L*(t*e+e^2) := by
  obtain ⟨T,δ,A,B,c,C,hT,hδ,_,_,hc,hC,hw⟩ := cloudTwoSided hp
  let K := |movingRate A|+1
  let L := K+|signalRate A|
  have hk : 0 < K := by unfold K; positivity
  have hl : 0 < L := by unfold L; positivity
  refine ⟨T,δ,T*c,T*C,K,L,hT,hδ,mul_pos hT hc,mul_pos hT hC,hk,hl,fun e he => ?_⟩
  obtain ⟨f,hf,_,_,hb⟩ := hw T ⟨hT,le_rfl⟩ e he
  refine ⟨f,hf.mild,hb,fun t ht => ⟨hf.signals t ht,fun q hq => ?_⟩⟩
  obtain ⟨h1,_,h2⟩ := hf.moving t ht q hq
  have hm : movingRate A ≤ K := by unfold K; linarith [le_abs_self (movingRate A)]
  have hn : K ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hs : signalRate A ≤ L := (le_abs_self _).trans (le_add_of_nonneg_left hk.le)
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _)),h2.trans ?_⟩
  rw [mul_add,mul_assoc (signalRate A)]
  exact add_le_add (mul_le_mul_of_nonneg_right hs (mul_nonneg ht.1 he.1.le))
    (mul_le_mul_of_nonneg_right (hm.trans hn) (sq_nonneg _))
end P23081
