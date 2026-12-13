# 13. twoscores · information.tex L62–68

常数先于整个极限路径选取，固定为 c/8 和 16(C+c)，其中 c,C 来自预算界。一个事件同时约束两个分数，参考律对任意正容差的联合超阈概率趋零。尺度含 1+|log δ|，不能省略。

## 论文原文

```tex
\begin{corollary}\label{twoscores}
In the joint limit $\delta,\eps\downarrow 0$ with $\delta^\theta(1+|\log\delta|)=o(\eps^2)$, there exist constants $0<c<C$ such that with probability tending to~$1$ under $P_\eps^\delta$, simultaneously for $a=a_-$ and $a=a_+$,
\[
 c\,X_a(T)^2\leq J_\delta(T)-J_\delta(0)\leq C\,X_a(T)^2 ,
\]
whereas under the reference law $P_0^\delta$ both readings satisfy $X_a(T)=o(\eps)$ in probability.
\end{corollary}
```

## 源码

- [PaperCloud.uniformTwoScores](../../review/ReviewUniform.lean#L8)
- [paperJoint](../../proofs/Paper.lean#L9)

## Lean 输出

```lean
P23081.PaperCloud.uniformTwoScores {h : R3 → ℝ} {T A B r c C : ℝ} (p : PaperCloud h T r A B c C) (hp : GasProfile h) :
  ∃ b D,
    0 < b ∧
      b < D ∧
        ∀ {ι : Type} {l : Filter ι} {δ ε : ι → ℝ} {g : ι → GasField},
          JointScale l δ ε →
            (∀ᶠ (i : ι) in l,
                CloudWindow h T (ε i) A B (g i) ∧ gasBudget (g i) T ∈ Set.Icc (c * ε i ^ 2) (C * ε i ^ 2)) →
              Filter.Tendsto (fun i => (initialEnsemble h (ε i) (δ i)).real (compared h (g i) (ε i) (δ i) T b D)) l
                  (nhds 1) ∧
                ∀ (η : ℝ),
                  0 < η →
                    Filter.Tendsto
                      (fun i =>
                        (initialEnsemble h 0 (δ i)).real
                          {z | ∃ a, (a = slowScore ∨ a = fastScore) ∧ η * ε i ≤ |speedReading a (δ i) T z|})
                      l (nhds 0)
P23081.paperJoint {h : R3 → ℝ} (hp : GasProfile h) :
  ∃ T r A B c C,
    PaperCloud h T r A B c C ∧
      ∃ g,
        (∀ e ∈ Set.Ioc 0 r, CloudWindow h T e A B (g e) ∧ gasBudget (g e) T ∈ Set.Icc (c * e ^ 2) (C * e ^ 2)) ∧
          ∀ {ι : Type} {l : Filter ι} {δ ε : ι → ℝ},
            JointScale l δ ε →
              (∃ b D,
                  0 < b ∧
                    b < D ∧
                      Filter.Tendsto
                        (fun i => (initialEnsemble h (ε i) (δ i)).real (compared h (g (ε i)) (ε i) (δ i) T b D)) l
                        (nhds 1)) ∧
                ∀ (η : ℝ),
                  0 < η →
                    Filter.Tendsto
                      (fun i =>
                        (initialEnsemble h 0 (δ i)).real
                          {z | ∃ a, (a = slowScore ∨ a = fastScore) ∧ η * ε i ≤ |speedReading a (δ i) T z|})
                      l (nhds 0)
def P23081.JointScale : {ι : Type} → Filter ι → (ι → ℝ) → (ι → ℝ) → Prop :=
fun {ι} l δ ε =>
  Filter.Tendsto δ l (nhdsWithin 0 (Set.Ioi 0)) ∧
    Filter.Tendsto ε l (nhdsWithin 0 (Set.Ioi 0)) ∧
      Filter.Tendsto (fun i => bridgeScale (δ i) diameterPower / ε i ^ 2) l (nhds 0)
def P23081.compared : (R3 → ℝ) → GasField → ℝ → ℝ → ℝ → ℝ → ℝ → Set Cloud :=
fun h f e d T c C =>
  {z |
    ∀ (a : R3 → ℝ),
      a = slowScore ∨ a = fastScore →
        informationRise h f e d T ∈ Set.Icc (c * speedReading a d T z ^ 2) (C * speedReading a d T z ^ 2)}
def P23081.speedReading : (R3 → ℝ) → ℝ → ℝ → Cloud → ℝ :=
fun a d T z => observedSpeed (evolve d) d a z T
```
