import GasMoving
open MeasureTheory Real Set Filter Topology
namespace P23081
structure CloudWindow (h : R3 → ℝ) (T e A B : ℝ) (f : GasField) : Prop where
  time : GasTime T
  small : ∀ v, |e*h v| ≤ 1/2
  mild : GasMild h e T f
  close : GasBound (f-freeCloud) T (A*e)
  firstOrder : GasBound (fun t x v => (f t x v-freeCloud t x v)/e-freeCloud t x v*h v) T (B*√T)
  lower : ∀ t ∈ Icc 0 T, ∀ x v, 1/2*freeCloud t x v * exp (-lossCoeff*t*speed v) ≤ f t x v
  signals : ∀ t ∈ Icc 0 T, ∀ a, a = slowScore ∨ a = fastScore →
    signal (f t) t a ∈ Icc (1/2*e) (3/2*e)
  moving : ∀ t ∈ Icc 0 T, ∀ q : ℝ, q = -1 ∨ q = 1 →
    let a := fun v => speed v^q
    |movingEntropy f t a - signal (f t) t a| ≤ movingRate A*e^2 ∧
    |signal (f t) t a - e| ≤ signalRate A*t*e ∧
    |movingEntropy f t a - e| ≤ signalRate A*t*e + movingRate A*e^2

theorem cloudWindowExists {h : R3 → ℝ} (hp : GasProfile h) :
    ∃ U δ A B : ℝ, 0 < U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧
    ∀ T ∈ Ioc 0 U, ∀ e ∈ Ioc 0 δ, ∃ f, CloudWindow h T e A B f := by
  obtain ⟨U,δ,A,B,hU,hδ,hA,hB,hw⟩ := cloudNorm hp
  obtain ⟨V,hv,hV⟩ := gasTimeExists
  obtain ⟨K,hK⟩ := hp.compact.exists_bound_of_continuous hp.smooth.continuous
  let L := |signalRate A|+1
  let H := |K|+1
  have hl : 0 < L := by unfold L; positivity
  have hh : 0 < H := by unfold H; positivity
  refine ⟨min (min U V) (1/2/L),min δ (1/2/H),A,B,by positivity,by positivity,hA,hB,
    fun T ht e he => ?_⟩
  have ht' := le_min_iff.mp ht.2
  have hu := le_min_iff.mp ht'.1
  have hT := hV T ⟨ht.1,hu.2⟩
  have he' := le_min_iff.mp he.2
  obtain ⟨f,hf,_,hd,hb⟩ := hw T ⟨ht.1,hu.1⟩ e ⟨he.1,he'.1⟩
  have hs (v : R3) : |e*h v| ≤ 1/2 := by
    have hk := hK v
    rw [Real.norm_eq_abs] at hk
    have hz : |h v| ≤ H := by unfold H; linarith [le_abs_self K]
    rw [abs_mul,abs_of_pos he.1]
    exact (mul_le_mul_of_nonneg_left hz he.1.le).trans ((le_div_iff₀ hh).mp he'.2)
  refine ⟨f,hT,hs,hf,hd,hb,fun _ ht => hf.gaussianLower hT hs ht,?_,?_⟩
  · intro t ha a hq
    have hz : GasScore h a := by
      rcases hq with rfl|rfl
      · exact slowGasScore hp
      exact fastGasScore hp
    apply hf.signalBounds hp hT he.1 hA.le hd ha hz
    have hr : signalRate A ≤ L := by unfold L; linarith [le_abs_self (signalRate A)]
    exact (mul_le_mul hr ha.2 ha.1 hl.le).trans
      (by rw [mul_comm]; exact (le_div_iff₀ hl).mp ht'.2)
  intro t ha q hq
  exact (hf.moving hp hT he.1 hs hA.le hd ha (powerGasScore hp q hq)).2
end P23081
