# Smale’s mean value problem

Let $p$ be a complex polynomial of degree $d \ge 2$. For each $z$, Smale's (1981) general theorem gives a critical point $c$ satisfying

$$
\frac{|p(z)-p(c)|}{|z-c|}\le 4\,|p'(z)|.
$$

| Scope | Hypothesis | Bound $A$ | Proof |
| --- | --- | --- | --- |
| Selected in `comparator.json` | Any complex polynomial | 4 | [Smale.lean](MeanValueProblem/Smale.lean) |

*(The two $(d-1)/d$ special cases [RealRoots.lean](MeanValueProblem/RealRoots.lean) and [SameNorm.lean](MeanValueProblem/SameNorm.lean) remain proved in the library as contextual modules outside `comparator.json`, as they are separately registered in [`PALOMAR-2026-11-30-000024`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000024&version=1).)*

If $z$ is critical, the proof takes $c=z$, using Lean’s convention for division by zero.

The general proof lifts a disk of regular values to an inverse branch through $z$. A proof of the Koebe one-quarter estimate bounds the derivative of that branch using the coefficients of a geometric series and a polynomial estimate on a set projecting onto the unit interval.

## Statements and verification

[Challenge.lean](Challenge.lean) contains Smale's general theorem statement `MeanValueProblem.mean_value_problem_leq_4` with a deliberate `sorry` placeholder. It comes from `FormalConjectures/Wikipedia/MeanValueProblem.lean` at commit `f606af160664c5a10952e9a957b100a1cd45bbeb`. [comparator.json](comparator.json) selects that theorem name and sets `"definition_names": []`. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake build
lake env leanchecker Solution
bash scripts/verify-comparator.sh
```

The comparison checks the solution with Lean, NanoDa, and con-ron. The script uses the toolchain’s unsandboxed mode on macOS and bubblewrap on Linux. To compare the statement bytes against an existing pinned source checkout, run `python3 scripts/check-upstream.py /path/to/formal-conjectures`.

The mathematical sources are [Smale (1981)](https://doi.org/10.1090/S0273-0979-1981-14858-8) and [Tischler (1989)](https://doi.org/10.1016/0885-064X(89)90019-8). The Lean source is released under the [Apache License 2.0](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
