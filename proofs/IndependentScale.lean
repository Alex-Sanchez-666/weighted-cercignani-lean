import PhysicalGap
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

structure IndependentScale (d U l a η ρ R K : ℝ) (N : ℕ) : Prop where
  diam : 0 < d
  short : U ≤ spatialWindow
  amp : l ∈ Icc 1 (3/2:ℝ)
  room : log l + spatialSlope*U ≤ a/2
  tilt : a ∈ Ioc 0 (1/8:ℝ)
  speed : 0 < η
  sep : 0 < ρ
  cutoff : 0 < R
  small : d*(4*R) < (ρ-2*d)*η
  depth : (N:ℝ)*d ≤ 1
  charge : 0 ≤ K
  cost : ∃ β : ℝ, 0 < β ∧ bandCost R η * surface univ + N * branchCost R η β ≤ ENNReal.ofReal K

theorem IndependentScale.slack (g : IndependentScale d U l a η ρ R K N) (ht : 0 ≤ U) : log l < a := by
  linarith [g.room,g.tilt.1,mul_nonneg spatialSlopePos.le ht]

theorem IndependentScale.loss (g : IndependentScale d U l a η ρ R K N) (ht : 0 ≤ U) :
    exp (-(a-a/2)*R^2) ≤ gapLoss d l a η ρ R K N := by
  have := g.charge
  have := g.sep
  have := g.speed
  have := g.diam
  have := excludedPos
  have := treeRateNonneg
  have := zero_lt_one.trans_le spatialRadiusOne
  have := sub_pos.mpr (g.slack ht)
  unfold gapLoss
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem IndependentScale.rate (g : IndependentScale d U l a η ρ R K N) (ht : 0 ≤ U) (k : ℕ) :
    exp (-(a-a/2)*R^2) ≤ gapRate d l a η ρ R K N k := by
  unfold gapRate
  linarith [g.loss ht,exp_pos (-(a-a/2)*R^2),show 0 ≤ (1/2:ℝ)^k by positivity]

theorem IndependentScale.basic (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ht : t ∈ Ioc 0 U) (hx : x ∈ deepDomain d s t) (y : GasTuple s) :
    |coupledGap f d t x y| ≤ pairWeight (a/2) t x y :=
  hw.tiltGap hp g.diam g.amp hb ⟨ht.1.le,ht.2.trans hU⟩ (ht.2.trans g.short)
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 spatialSlopePos.le)).trans g.room) hx y

theorem IndependentScale.high (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ht : t ∈ Ioc 0 U) (hx : x ∈ deepDomain d s t) (hv : SameVel x y)
    (he : R^2 ≤ treeEnergy x) (hH : exp (-(a-a/2)*R^2) ≤ H) :
    |coupledGap f d t x y| ≤ H * pairFlow a t x y :=
  (g.basic hw hp hb hU ht hx y).trans ((pairFlowHigh ht.1.le (by linarith [g.tilt.1]) hv he).trans
    (mul_le_mul_of_nonneg_right hH (pairFlowPos _ _ _ _).le))
theorem IndependentScale.crude (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ht : t ∈ Ioc 0 U) (hx : x ∈ deepDomain d s t) (y : GasTuple s) :
    |coupledGap f d t x y| ≤ pairFlow a t x y := by
  refine (g.basic hw hp hb hU ht hx y).trans (le_trans ?_ (pairFlowLower ht.1.le a x y))
  have hh (z : GasTuple s) : tiltTuple (a/2) t z ≤ tiltTuple a t z := by
    simpa using tiltHigh (show a/2 ≤ a by linarith [g.tilt.1]) t (treeEnergyNonneg z)
  exact add_le_add (hh x) (hh y)

theorem IndependentScale.childControl (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (hH : exp (-(a-a/2)*R^2) ≤ H) (ih : GapEstimate f d U a η H N k)
    (hs : s + (k+1) ≤ N) (ht : t ∈ Ioc 0 U) (hc : ClearPast d η t x)
    (hv : PositionGap (s*d) x y) (he : treeEnergy x ≤ R^2)
    (hn : ‖n‖ = 1) (hx : attachParticle d x i w n ∈ deepDomain d (s+1) t)
    (hz : x ∈ permitted ρ s) (ho : (n,w) ∉ branchException d η R x i) :
    |coupledGap f d t (attachParticle d x i w n) (attachParticle 0 y i w n)| ≤
      H * pairFlow a t (attachParticle d x i w n) (attachParticle 0 y i w n) := by
  have hh := hv.child g.diam.le i w hn
  by_cases hl : ‖w‖ ≤ R
  · have ha (j : Fin s) : ‖(x j).2‖ ≤ R := by nlinarith [speedEnergy x j,g.cutoff]
    refine ih (s+1) (by omega) t ht _ _ hx (hc.extend g.diam g.speed hn hz g.small ha hl ho) ?_
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hh
  apply g.high hw hp hb hU ht hx hh.1 _ hH
  rw [branchEnergy d x i w n hn]
  nlinarith [treeEnergyNonneg x,g.cutoff]

theorem IndependentScale.row (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (hH : exp (-(a-a/2)*R^2) ≤ H) (ih : GapEstimate f d U a η H N k)
    (hs : s + (k+1) ≤ N) (ht : t ∈ Ioc 0 U) (hc : ClearPast d η t x)
    (hv : PositionGap (s*d) x y) (he : treeEnergy x ≤ R^2)
    (hx : TraceChildren d t x) (i : Fin s) :
    |gapRow f d t x y i| ≤ (1+‖(x i).2‖^2) * (pairFlow a t x y*spatialRadius) *
      (H*treeRate + 4*K + if x ∈ permitted ρ s then 0 else treeRate) := by
  let C := (1+‖(x i).2‖^2) * (pairFlow a t x y*spatialRadius)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg (pairFlowPos _ _ _ _).le
    (zero_le_one.trans spatialRadiusOne))
  have h₀ := (exp_pos _).le.trans hH
  have hu : t ∈ Icc 0 spatialWindow := ⟨ht.1.le,ht.2.trans g.short⟩
  have hcost : (surface.prod volume) (branchException d η R x i) ≤ ENNReal.ofReal K := by
    obtain ⟨β,hβ,hcostβ⟩ := g.cost
    refine (branchExceptionBound hβ d η R x i).trans (le_trans ?_ hcostβ)
    exact add_le_add le_rfl (mul_le_mul_right' (by exact_mod_cast (show s ≤ N by omega)) _)
  let J := H + if x ∈ permitted ρ s then 0 else 1
  have hJ : 0 ≤ J := add_nonneg h₀ (by split <;> norm_num)
  refine le_trans (rowPenalty (branchExceptionMeas d η R x i) g.charge hcost hC
    (mul_nonneg hJ hC) (g := fun w n => inner ℝ ((x i).2-w) n *
      coupledGap f d t (attachParticle d x i w n) (attachParticle 0 y i w n)) ?_) ?_
  · filter_upwards [hx i] with w h₁
    filter_upwards [h₁,surfaceUnit] with n hn hn'
    have hbase := g.crude hw hp hb hU ht hn (attachParticle 0 y i w n)
    constructor
    · simpa only [one_mul] using pairChildCost g.diam.le hu g.tilt.2 hn' zero_le_one
        (hbase.trans_eq (one_mul _).symm)
    intro ho
    apply pairChildCost g.diam.le hu g.tilt.2 hn' hJ
    unfold J
    split
    next hz =>
      rw [add_zero]
      exact g.childControl hw hp hb hU hH ih hs ht hc hv he hn' hn hz ho
    exact hbase.trans (le_mul_of_one_le_left (pairFlowPos _ _ _ _).le (le_add_of_nonneg_left h₀))
  unfold J C
  split <;> apply le_of_eq <;> ring
theorem IndependentScale.passage (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (hH : exp (-(a-a/2)*R^2) ≤ H) (ih : GapEstimate f d U a η H N k)
    (hs : s + (k+1) ≤ N) (ht : t ∈ Ioc 0 U) (hc : ClearPast d η t x)
    (hv : PositionGap (s*d) x y) (he : treeEnergy x ≤ R^2)
    (hx : x ∈ deepDomain d s t) :
    |∫ r in Ioc 0 t, ∑ i, gapRow f d r (freeTrack t x r) (freeTrack t y r) i| ≤
      (H/2 + R^2*spatialRadius*(4*K+treeRate*(N^2*(4*ρ/η))))*pairFlow a t x y := by
  have hm : MeasurableSet {r | freeTrack t x r ∉ permitted ρ s} :=
    (show Measurable (freeTrack t x) by unfold freeTrack back; fun_prop) (permittedMeas ρ s).compl
  have ht' : t ≤ 1 := by linarith [ht.2,hU,hw.time.small]
  refine clockPenalty hm (nearRestricted hc.separated g.speed g.sep.le t (by omega : s ≤ N))
    ⟨ht.1.le,ht'⟩ (treeEnergyNonneg x) (pairWeightPos a t x y).le he ((exp_pos _).le.trans hH) g.charge ?_
  filter_upwards [hc.traceChildren g.diam ht.1 hx,ae_restrict_mem measurableSet_Ioc] with r hr hu
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    g.row hw hp hb hU hH ih hs ⟨hu.1,hu.2.trans ht.2⟩ (hc.free ⟨hu.1.le,hu.2⟩)
      (hv.free t r) he hr i).trans_eq ?_)
  rw [← Finset.sum_mul,← Finset.sum_mul,pairFlowFree]
  by_cases hn : freeTrack t x r ∈ permitted ρ s
  · rw [if_pos hn,indicator_of_notMem (show r ∉ {b | freeTrack t x b ∉ permitted ρ s} from not_not.mpr hn)]
    rfl
  rw [if_neg hn,indicator_of_mem (show r ∈ {b | freeTrack t x b ∉ permitted ρ s} from hn)]
  rfl
theorem IndependentScale.start (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (hs : s ≤ N) (ht : t ∈ Ioc 0 U) (hc : ClearPast d η t x)
    (hv : PositionGap (s*d) x y) :
    |coupledGap f d 0 (freeTrack t x 0) (freeTrack t y 0)| ≤
      (N*excludedCoeff*d + (N*d)*(a-log l)⁻¹) * pairFlow a t x y := by
  have ht' := ht.1.le.trans ht.2
  have hs' : (s:ℝ) ≤ N := by exact_mod_cast hs
  have hs₁ := mul_le_mul_of_nonneg_right hs' g.diam.le
  have hs₂ := sub_pos.mpr (g.slack ht')
  have hs₃ := excludedPos
  have hd := g.diam
  have hh := hw.tiltStart hp hd g.amp.1 hb (g.slack ht') (hc.permit ⟨le_rfl,ht.1⟩)
    (hv.free t 0) ⟨by positivity,hs₁.trans g.depth⟩
  rw [pairWeightFree] at hh
  exact hh.trans (mul_le_mul (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' hs₃.le) hd.le)
    (mul_le_mul_of_nonneg_right hs₁ (by positivity))) (pairFlowLower ht.1.le a x y)
      (pairWeightPos _ _ _ _).le (by positivity))

theorem IndependentScale.iterate (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T) (k : ℕ) :
    GapEstimate f d U a η (gapRate d l a η ρ R K N k) N k := by
  induction k with
  | zero =>
    intro s hs t ht x y hx hc hv
    have h₀ := (exp_pos _).le.trans (g.loss (ht.1.le.trans ht.2))
    refine (g.crude hw hp hb hU ht hx y).trans
      (le_mul_of_one_le_left (pairFlowPos _ _ _ _).le ?_)
    rw [gapRate,pow_zero]
    linarith
  | succ k ih =>
    intro s hs t ht x y hx hc hv
    have hu := ht.1.le.trans ht.2
    rcases le_total (R^2) (treeEnergy x) with he|he
    · exact g.high hw hp hb hU ht hx hv.1 he (g.rate hu (k+1))
    rw [hw.gapLaw hp g.diam ⟨ht.1.le,ht.2.trans hU⟩
      (ht.2.trans (g.short.trans windowShort)) hx (hc.closed g.diam ht.1) hc.segment hv.1]
    have h₁ := g.start hw hp hb hU (by omega : s ≤ N) ht hc hv
    have h₂ := g.passage hw hp hb hU (g.rate hu k) ih hs ht hc hv he hx
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_mul,gapRateStep]
    apply mul_le_mul_of_nonneg_right _ (pairFlowPos _ _ _ _).le
    unfold gapLoss
    linarith [exp_pos (-(a-a/2)*R^2)]

theorem IndependentScale.diagonal (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ht : t ∈ Ioc 0 U) (hs : s+k ≤ N) :
    ∀ᵐ x : GasTuple s, ClearPast d η t x →
      |physicalSeries f d t x - tupleDensity f t x| ≤
        (2*gapRate d l a η ρ R K N k) * tiltTuple (a+spatialSlope*t) t x := by
  filter_upwards [deepDomainAE g.diam ht.1.le s,incomingSeriesAE g.diam ht.1.le f s] with x hx he
  intro hc
  have hv : PositionGap (s*d) x x := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) g.diam.le
  rw [← he]
  refine (g.iterate hw hp hb hU k s hs t ht x x hx hc hv).trans ?_
  have hh : growing (tiltTuple a t x) (treeEnergy x) t ≤ tiltTuple (a+spatialSlope*t) t x := by
    rw [tiltRaise,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (energyWeight t x) (mul_nonneg spatialSlopePos.le ht.1.le)
  rw [pairFlow,growing,pairWeight,← two_mul,mul_assoc,← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num)
    ((exp_pos _).le.trans (g.rate (ht.1.le.trans ht.2) k)))
theorem IndependentScale.physicalGap (g : IndependentScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ha : a ≤ 1/16) (ht : t ∈ Ioc 0 U) (hs : s+k ≤ N) :
    (∫ x : GasTuple s, |physicalSeries f d t x - tupleDensity f t x|) ≤
      physicalError d l a η ρ R K N k s := by
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.trans hU⟩
  have hz : t ∈ Icc 0 1 := ⟨ht.1.le,by linarith [ht'.2,hw.time.small]⟩
  have hb' : 2*a ∈ Icc 0 (1/8:ℝ) := ⟨by linarith [g.tilt.1],by linarith⟩
  have hk := (exp_pos _).le.trans (g.rate (ht.1.le.trans ht.2) k)
  have hi := (hw.physicalDensity hp g.diam ht.1.le s).2.int.sub' (hw.tupleInt ht' s)
  refine riskSplit hi hb' ⟨hb'.2,le_rfl⟩ g.diam hz g.cutoff hk ?_ ?_
  · filter_upwards [g.diagonal hw hp hb hU ht hs] with x hx
    intro hc
    have hh : a+spatialSlope*t ≤ 2*a := by
      linarith [g.room,g.tilt.1,log_nonneg g.amp.1,mul_le_mul_of_nonneg_left ht.2 spatialSlopePos.le]
    exact (hx hc).trans (mul_le_mul_of_nonneg_left (tiltMono hh t x) (by positivity))
  filter_upwards [deepDomainAE g.diam ht.1.le s,incomingSeriesAE g.diam ht.1.le f s] with x hx he
  change |physicalSeries f d t x - tupleDensity f t x| ≤ _
  rw [← he,two_mul]
  exact (g.basic hw hp hb hU ht hx x).trans (add_le_add
    (tiltMono (by linarith [g.tilt.1]) t x) (tiltMono (by linarith [g.tilt.1]) t x))

end P23081
