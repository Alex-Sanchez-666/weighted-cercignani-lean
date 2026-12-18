import ShearDet
open MeasureTheory Real Set Filter Topology
namespace P23081
noncomputable section
variable {N : ℕ} {d : ℝ} {i j : Fin N} {z : GasTuple N}

def lineAt (z u : GasTuple N) (r : ℝ) := z+r • u

theorem lineZero (z u : GasTuple N) : lineAt z u 0 = z := by simp [lineAt]

theorem lineDeriv (z u : GasTuple N) : HasDerivAt (lineAt z u) u 0 := by
  simpa only [one_smul,lineAt] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z

theorem lineSlope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : GasTuple N → E} (hf : DifferentiableAt ℝ f z) (u : GasTuple N) :
    HasDerivAt (fun r => f (lineAt z u r)) (fderiv ℝ f z u) 0 := by
  have hh : HasFDerivAt f (fderiv ℝ f z) (lineAt z u 0) := by rw [lineZero]; exact hf.hasFDerivAt
  exact hh.comp_hasDerivAt _ (lineDeriv z u)

theorem lineX (z u : GasTuple N) (k : Fin N) :
    HasDerivAt (fun r => (lineAt z u r k).1) (u k).1 0 := by
  simpa only [one_smul,lineAt,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.smul_fst] using
    ((hasDerivAt_id' (0:ℝ)).smul_const (u k).1).const_add (z k).1

theorem lineV (z u : GasTuple N) (k : Fin N) :
    HasDerivAt (fun r => (lineAt z u r k).2) (u k).2 0 := by
  simpa only [one_smul,lineAt,Pi.add_apply,Pi.smul_apply,Prod.snd_add,Prod.smul_snd] using
    ((hasDerivAt_id' (0:ℝ)).smul_const (u k).2).const_add (z k).2

def hitVector (d : ℝ) (i j : Fin N) (z : GasTuple N) :=
  sepX i j z + exitRoot d i j z • sepV i j z

def hitSlope (d : ℝ) (i j : Fin N) (z u : GasTuple N) :=
  atTime (exitRoot d i j z) u i-atTime (exitRoot d i j z) u j +
    fderiv ℝ (exitRoot d i j) z u • sepV i j z

theorem hitVectorDeriv (h : transverse d i j z) (u : GasTuple N) :
    HasDerivAt (fun r => hitVector d i j (lineAt z u r)) (hitSlope d i j z u) 0 := by
  have hh := ((lineX z u i).fun_sub (lineX z u j)).fun_add
    ((lineSlope (rootDiff h) u).fun_smul ((lineV z u i).fun_sub (lineV z u j)))
  simp only [lineZero] at hh
  have he : hitSlope d i j z u = (u i).1-(u j).1 +
      (exitRoot d i j z • ((u i).2-(u j).2) +
        fderiv ℝ (exitRoot d i j) z u • ((z i).2-(z j).2)) := by
    unfold hitSlope atTime sepV; module
  rw [he]
  exact hh

theorem hitVectorSq (ha : qa i j z ≠ 0) (hg : 0 ≤ grazingEq d i j z) :
    inner ℝ (hitVector d i j z) (hitVector d i j z) = d^2 := by
  have he : qa i j z*(exitRoot d i j z)^2+qb i j z*exitRoot d i j z+qc i j d z = 0 := by
    unfold exitRoot
    field_simp
    have hh := Real.sq_sqrt hg
    unfold grazingEq at hh ⊢
    nlinarith
  unfold hitVector
  rw [real_inner_self_eq_norm_sq,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm (sepV i j z),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold qa qb qc at he
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  linarith

theorem hitSlopeOrthogonal (h : transverse d i j z) (hg : 0 < grazingEq d i j z)
    (u : GasTuple N) : inner ℝ (hitSlope d i j z u) (hitVector d i j z) = 0 := by
  have hc : Continuous (grazingEq d i j) := by unfold grazingEq qa qb qc sepV sepX; fun_prop
  have ha : Continuous (qa i j) := by unfold qa sepV; fun_prop
  have ht : Tendsto (lineAt z u) (𝓝 0) (𝓝 z) := by simpa only [lineZero] using (lineDeriv z u).continuousAt.tendsto
  have hd := (hitVectorDeriv h u).inner ℝ (hitVectorDeriv h u)
  have he := hd.congr_of_eventuallyEq (f₁ := fun _ => d^2) (by
    filter_upwards [ht.eventually (ha.continuousAt.eventually_ne h.1),
      ht.eventually (hc.continuousAt.eventually (lt_mem_nhds hg))] with r hr hs
    exact (hitVectorSq hr (le_of_lt hs)).symm)
  have hh := he.unique (hasDerivAt_const _ _)
  rw [lineZero,real_inner_comm (hitSlope d i j z u)] at hh
  linarith
end
end P23081
