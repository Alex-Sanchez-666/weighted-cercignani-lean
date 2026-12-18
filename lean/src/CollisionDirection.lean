import CollisionMode
import IsotropicComparison
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

theorem surfaceNotZero : surface ≠ 0 := by
  intro he
  have hh := sphereRadial (F := fun _ => 1) measurable_const
  simp [he] at hh

noncomputable def pairJump (g : R3 → ℝ) (n : R3) (p : R3 × R3) :=
  g (afterPlus (p,‖p.1-p.2‖ • n))+g (afterMinus (p,‖p.1-p.2‖ • n))-g p.1-g p.2

theorem jumpInvariant (hc : Continuous g)
    (hj : ∀ᵐ z ∂sphereBase, pairJump g z.2 z.1 = 0) : PairInvariant g := by
  haveI : NeZero surface := ⟨surfaceNotZero⟩
  have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (show ∀ᵐ z ∂((volume.prod volume).prod surface), pairJump g z.2 z.1 = 0 from hj))
  obtain ⟨n,hn⟩ := hh.exists
  have hm : Continuous (pairJump g n) := by unfold pairJump afterPlus afterMinus; fun_prop
  have he : pairJump g n = fun _ => 0 :=
    (hm.ae_eq_iff_eq (volume.prod volume) continuous_const).mp hn
  intro c u v huv
  have hi (w : R3) : g (c+w)+g (c-w) = g (c+‖w‖ • n)+g (c-‖w‖ • n) := by
    have ha := congrFun he (splitPair c ((2:ℝ) • w))
    simp only [pairJump,splitDiff,(afterSplit _ _ _).1,(afterSplit _ _ _).2,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ha
    simp only [splitPair,smul_smul,← mul_assoc] at ha
    norm_num at ha
    linarith
  rw [hi u,hi v,huv]

theorem jumpDiagonal (g : R3 → ℝ) (n x : R3) : pairJump g n (x,x) = 0 := by
  simp only [pairJump,afterPlus,afterMinus,sub_self,norm_zero,zero_smul,add_zero,sub_zero,
    show (1/2:ℝ) • (x+x) = x by module]
  ring
end P23081
