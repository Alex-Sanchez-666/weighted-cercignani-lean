import SphereFamily
open MeasureTheory Real Set Filter Topology Metric
namespace P23081
variable {k a b : ℝ} {w : ℝ → Six} {g : ℝ → ℝ}

theorem Family.momentCoord (h : Family k a b w g)
    (hw : ∀ r, 0 < r → ContinuousAt w r) (e : ℝ) (i : Fin 6) :
    (∫ x : R3, (density g e x-M x)*w (speed x) i) = e*vec 0 0 a 0 b 0 i := by
  have hm : Continuous M := by unfold M gaussian; fun_prop
  have hd : Continuous (density g e) :=
    hm.mul (continuous_const.add (continuous_const.mul h.1.continuous))
  have hv : Continuous (fun x : R3 => w (speed x)) := by
    have hs : Continuous speed := by unfold speed; fun_prop
    exact continuous_iff_continuousAt.mpr fun x => (hw _ (speed_pos x)).comp hs.continuousAt
  have hi : Integrable (fun x => (density g e x-M x) • w (speed x)) := by
    apply ((hd.sub hm).smul hv).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0:R3) 2)
    intro x hx
    have hx' : 2 ≤ ‖x‖ := le_of_not_gt fun h => hx (by simpa [mem_closedBall] using h.le)
    simp [h.densityTail e x hx']
  have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).integral_comp_comm hi
  rw [(h.2.2.1 e).1] at he
  exact he

def FixedMoments (f : R3 → ℝ) : Prop :=
  (∫ x, f x-M x) = 0 ∧ (∫ x, (f x-M x) • x) = 0 ∧ (∫ x, (f x-M x)*‖x‖^2) = 0

def FixedWeightedEnergy (q : ℝ) (f : R3 → ℝ) : Prop :=
  (∫ x, (f x-M x)*(‖x‖^2*speed x^q)) = 0

theorem Family.physicalMoments (h : Family k a b w g)
    (hw : ∀ r, 0 < r → ContinuousAt w r) (hm : ∀ r, w r 0 = 1 ∧ w r 1 = (r-1)^2)
    (e : ℝ) : FixedMoments (density g e) := by
  have h₀ := h.momentCoord hw e 0
  have h₁ := h.momentCoord hw e 1
  refine ⟨?_,(h.2.2.1 e).2,?_⟩
  · simpa [fun r => (hm r).1,vec] using h₀
  simpa [fun r => (hm r).2,vec,speed] using h₁

theorem Family.allMoments (h : Family k a b (v k) g) (e : ℝ) :
    FixedMoments (density g e) ∧ FixedWeightedEnergy (k-2) (density g e) ∧
      FixedWeightedEnergy k (density g e) := by
  have hw : ∀ r, 0 < r → ContinuousAt (v k) r := fun r hr => (regular k r hr).continuousAt
  have hs (x : R3) : speed x - 1 = ‖x‖ := by simp [speed]
  refine ⟨h.physicalMoments hw (fun _ => ⟨rfl,rfl⟩) e,?_,?_⟩
  · have he := h.momentCoord hw e 3
    change (∫ x, (density g e x-M x)*((speed x-1)^2*speed x^(k-2))) = e*0 at he
    simpa only [hs,mul_zero] using he
  have he := h.momentCoord hw e 5
  change (∫ x, (density g e x-M x)*((speed x-1)^2*speed x^k)) = e*0 at he
  simpa only [hs,mul_zero] using he
end P23081
