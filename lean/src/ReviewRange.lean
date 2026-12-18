import ReviewTesting
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {a b : ℝ} {U V : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

def Realizes (a b : ℝ) (S : ℝ → U) (A : ℝ → V) (y : V) :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Icc a b ∧
    ContDiff ℝ ∞ (fun x : R3 => g ‖x‖) ∧
    Integrable (fun r => g r • (S r,A r)) μR ∧
    (∫ x : R3, (M x*g ‖x‖) • (S ‖x‖,A ‖x‖)) = (0,y)

theorem paperCompatibility (ha : 0 < a) (hab : a < b) {S : ℝ → U} {A : ℝ → V}
    (hS : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ S r)
    (hA : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ A r) (y : V) :
    Realizes a b S A y ↔ ∀ z : V →L[ℝ] ℝ,
      (∃ l : U →L[ℝ] ℝ, ∀ r ∈ Ioo a b, z (A r) = l (S r)) → z y = 0 := by
  have h := paperRange ha hab (fun r => (S r,A r))
    (fun r hr => (hS r hr).prodMk (hA r hr)) ((0:U),y)
  refine h.trans ?_
  constructor
  · rintro he z ⟨l,hl⟩
    have hu := he (z.comp (ContinuousLinearMap.snd ℝ U V) -
      l.comp (ContinuousLinearMap.fst ℝ U V)) (fun r hr => by simp [hl r hr])
    simpa using hu
  intro he m hm
  exact he (m.comp (ContinuousLinearMap.inr ℝ U V))
    ⟨-(m.comp (ContinuousLinearMap.inl ℝ U V)),fun r hr => by
      change m (0,A r) = -m (S r,0)
      rw [eq_neg_iff_add_eq_zero,← map_add]
      simpa using hm r hr⟩

theorem paperAllTargets (ha : 0 < a) (hab : a < b) {S : ℝ → U} {A : ℝ → V}
    (hS : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ S r)
    (hA : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ A r) :
    (∀ y : V, Realizes a b S A y) ↔ ∀ z : V →L[ℝ] ℝ,
      (∃ l : U →L[ℝ] ℝ, ∀ r ∈ Ioo a b, z (A r) = l (S r)) → z = 0 := by
  simp_rw [paperCompatibility ha hab hS hA]
  constructor
  · intro h z hz
    exact ContinuousLinearMap.ext fun y => h y z hz
  intro h y z hz
  rw [h z hz]
  rfl
end P23081
