# The strong Cercignani inequality in Lean 4

Formal proofs accompanying Qihang Wang and Zhiyi Li, *The strong Cercignani inequality for the Boltzmann equation with and without exponential moments*.

[Zenodo v4](https://doi.org/10.5281/zenodo.25370100) · [Proofs cited in v4](https://github.com/Alex-Sanchez-666/weighted-cercignani-lean/tree/a75182a3f9d28a6876c96a6ca28631d60516dbea) · [Proof guide](Proof-Guide.md) · [Statement index](correspondence.json) · [Lean types](evidence/ReadFinal.log)

The tag `cercignani-lean-r1` fixes the proofs for the published Zenodo v4 preprint. The [v4 proof guide](Proof-Guide.md) links all 27 numbered results and 20 supplementary arguments to the published PDF and the Lean sources. The [v4 index](correspondence.json) also gives the TeX line ranges. The [v4 statement inventory](lean/audit/claims.json) records the exact TeX source lines and printed pages. Lean identifiers are preserved so that links into the verified proof files remain stable. The proof sources are unchanged from the commit cited on page 50. The [v1 source tree](https://github.com/Alex-Sanchez-666/weighted-cercignani-lean/tree/zenodo-v1) remains available for [the earlier paper](https://doi.org/10.5281/zenodo.25115851).

The authors used OpenAI's GPT-6.3 Astra to develop the Lean 4 formalization. The printed mathematical arguments and their correspondence to the formal statements remain the authors' responsibility.

## Inspect the evidence

Run `python3 -B check.py` from this directory with Python 3.10 or later. It checks the source inventory, links and recorded evidence. [Kernel replay](evidence/KernelReplay.log) reports 1,364 project modules and 7,607 distinct theorem constants including auxiliary proofs. The [axiom report](evidence/AuditFinal.log) lists only propext, Classical.choice and Quot.sound. The selected 481 terms include both theorems and definitions. The formal propositions and their hypotheses determine the scope of the verification.

## Rebuild with Lean 4.24.0

Use Linux with elan, Python, Git and GNU sha256sum. The scripts build in fresh directories. The base stage checks 1,358 modules. The second stage builds six supplementary modules, checks declaration types and replays the full collection. The code-only distribution uses a frozen inventory of theorem statements in place of manuscript files.

```bash
set -eo pipefail
work="$(mktemp -d)"
mathlib="$work/mathlib4"
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git "$mathlib"
(cd "$mathlib" && lake exe cache get)
python3 -B lean/verify.py "$mathlib" --preflight --output-root "$work"
python3 -B lean/verify.py "$mathlib" --jobs 2 --threads 2 --output-root "$work" | tee "$work/base.log"
base="$(sed -n 's/^VERIFIED //p' "$work/base.log" | tail -1)"
test -f "$base/MODULES_VERIFIED"
python3 -B replay.py "$mathlib" "$base" --output-root "$work"
```

Check for `REPLAY_OK` and the file `ALL_VERIFIED` in the last output directory. The Lean sources match those of the archived replay. The text of the paper is distributed separately through Zenodo.

