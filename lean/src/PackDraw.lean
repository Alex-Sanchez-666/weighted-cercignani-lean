import DrawMap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def unpackDraw (s : ℕ) (z : Cloud) : GasTuple s :=
  if h : s = z.1 then fun i => (z.2.1 (Fin.cast h i), z.2.2 (Fin.cast h i)) else 0

lemma unpack_meas (s : ℕ) : Measurable (unpackDraw s) := by
  apply cloudMeas
  intro n
  by_cases h : s = n
  · subst n
    simp [unpackDraw]
    fun_prop
  simp only [unpackDraw,h,dif_neg,not_false_eq_true]
  exact measurable_const

lemma single_sector (s : ℕ) (G : Measure GasState) :
    independentCloud (Measure.dirac s) G = (sample G s).map (packSector s) := by
  ext E hE
  rw [independentCloud,Measure.sum_apply _ hE,tsum_eq_single s]
  · simp
  intro n hn
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),Set.indicator_of_notMem
    (show s ∉ ({n} : Set ℕ) from Ne.symm hn)]
  simp

lemma pack_KL {U : Measure (GasTuple s)} [IsProbabilityMeasure U] (g : SamplerProfile) :
    klDiv (U.map (packSector s)) (g.cloud (Measure.dirac s)) = klDiv U (sample g.law s) := by
  rw [SamplerProfile.cloud,single_sector]
  exact entropy_injection (packSectorMeas s) (unpack_meas s)
    (fun x => by funext i; simp [packSector,unpackDraw])

end P23081.V3

