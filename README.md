# Smale’s mean value problem

Let $p$ be a complex polynomial of degree $d \ge 2$. For each $z$, these theorems give a critical point $c$ satisfying

$$
\frac{|p(z)-p(c)|}{|z-c|}\le A\,|p'(z)|.
$$

| Hypothesis | Bound $A$ | Proof |
| --- | --- | --- |
| Any complex polynomial | 4 | [Smale.lean](MeanValueProblem/Smale.lean) |
| Every solution of $p(x)=p(z)$ has imaginary part equal to that of $z$ | $(d-1)/d$ | [RealRoots.lean](MeanValueProblem/RealRoots.lean) |
| All solutions of $p(x)=p(z)$ other than $z$ are equally distant from $z$ | $(d-1)/d$ | [SameNorm.lean](MeanValueProblem/SameNorm.lean) |

If $z$ is critical, each proof takes $c=z$, using Lean’s convention for division by zero.

The general proof lifts a disk of regular values to an inverse branch through $z$. A proof of the Koebe one-quarter estimate bounds the derivative of that branch using the coefficients of a geometric series and a polynomial estimate on a set projecting onto the unit interval. In the real-root case, Gauss–Lucas places the critical points on a line. Integrating a bound on the derivative along a segment to a selected critical point gives the stated ratio. In the equal-distance case, the proof bounds a squared Vandermonde determinant and takes a product over the critical points with multiplicity.

## Statements and verification

[Challenge.lean](Challenge.lean) contains the three upstream theorem statements with deliberate `sorry` placeholders. All three come from `FormalConjectures/Wikipedia/MeanValueProblem.lean` at commit `f606af160664c5a10952e9a957b100a1cd45bbeb`. [comparator.json](comparator.json) selects all three theorem names and sets `"definition_names": []`. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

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
