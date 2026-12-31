# Licenses, adaptations and dependencies

## Material in this repository

YURI ODAGIRI releases this project's own code and comparison files under the [Apache License, Version 2.0](LICENSE). This includes the adaptations and restatements below from the same author's earlier [OrbitProof development](https://github.com/ixixi/relative-subspace-approximation/tree/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d).

- [Flexible.lean](Champernowne/Old/Flexible.lean) adapts `OrbitProof.Orbit.Basic`, `Joint`, `Families` and `Field` to common rounded scales.
- [Separation.lean](Champernowne/Old/Separation.lean) adapts `OrbitProof.Algebra.Separation` to these scales.
- [Challenge.lean](PalomarCH/Challenge.lean) restates the definitions of `OrbitProof.k` and `OrbitProof.factorialSeries` from [Basic.lean](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/OrbitProof/Orbit/Basic.lean) and [Series.lean](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/OrbitProof/Orbit/Factorial/Series.lean).

[Challenge.lean](PalomarCH/Challenge.lean) also reproduces OpenAI's `MvPolynomial.coeff` abbreviation from [Coefficient.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Coefficient.lean#L12-L14) via the [OrbitProof port](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/vendor/oai/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Coefficient.lean). It retains the exponent-first argument order and the body `AddMonoidAlgebra.coeff p m`. The Challenge supplies a new docstring and places the abbreviation in a public section. This definition is under the [Apache License, Version 2.0](LICENSE).

The [paper](paper/main.pdf) and [LaTeX source](paper/main.tex) of *Algebraic independence of Champernowne constants over fields of digit and Mahler values*, YURI ODAGIRI, [Hexagon 2612.12991v1](https://hexagonmath.org/abs/2612.12991v1), [Zenodo 10.5281/zenodo.25823126](https://doi.org/10.5281/zenodo.25823126), are licensed separately under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

## Imported developments

The [Lake manifest](lake-manifest.json) pins external dependencies. Their own licenses and notices apply. The license of this repository does not extend to the external OrbitProof repository or its dependencies.

- [OrbitProof](https://github.com/ixixi/relative-subspace-approximation/tree/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d) supplies the earlier Lean results used in the proof. The corresponding paper is [A relative subspace theorem and sharp multiplicative approximation with sparse perturbations](https://hexagonmath.org/abs/2612.12916v1).
- [OpenAI's mathematics library](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) supplies the curve-period Subspace Theorem and results on π. OrbitProof includes the [port to Lean 4.35.0](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/vendor/oai/README.md) with its [Apache-2.0 license](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/vendor/oai/LICENSE).
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its dependencies provide the common mathematical library used by the statements and proofs. See the [Mathlib license](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).
