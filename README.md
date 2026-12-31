# Algebraic independence of Champernowne constants over fields of digit and Mahler values

YURI ODAGIRI · Preprint c04 · 31 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean library](Champernowne.lean) · [Results and proofs](checks/Claims.tsv)

Concatenate the positive integers in base $b$ after the radix point to obtain $C_b$. The family of all $C_b$ with $b\ge 2$ an integer is algebraically independent over the compositum of the digit and Mahler fields defined in the paper. In particular, $C_2$ and $C_4$ are [algebraically independent](Champernowne/Main/Independence.lean#L53-L61) even though their bases are multiplicatively dependent. The proof uses poles of rational functions to distinguish contributions with the same exponential rate.

**Lean 4 formalization.** All five main theorems (A–E), four lemmas, three propositions and two corollaries are [proved in Lean 4](checks/Claims.tsv). The proofs use at most the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. None relies on an unproved external theorem.

The larger family in Theorem A includes the moments indexed by nonnegative integer powers and a continuum of normal numbers in each base. For each digit length we can list the integers in ascending or descending order, keeping the digits within each integer intact. In the presence of all the moments, Theorem E characterizes the choices of orderings for which the moving lower bound holds. At each base, for each finite selection of distinct mask labels, there must be a window length such that the selected columns and the column of ones are linearly independent on every sufficiently late window of that length. Distinct labels may carry identical masks.

## Where to start in Lean

Start with [`theoremA_classical`](Champernowne/Main/Independence.lean#L29-L33) for independence over the compositum of the digit and Mahler fields. The result remains valid [after adjoining the field of curve periods](Champernowne/Main/Period.lean#L19-L22). Both results are unconditional.

Lean proves the general statements as implications with the hypotheses given in the paper. For example, [Theorem A](Champernowne/Main/Independence.lean#L35-L39) allows us to adjoin any subfield $\Omega$ of $\mathbb C$ containing the algebraic numbers and satisfying the [single-place Subspace Theorem](Champernowne/Support/Input.lean#L33-L41) `ST₀ Ω`. Lean proves `ST₀ Ω` for the algebraic numbers ([`st₀_bot`](Champernowne/Core/Input.lean#L21)) and for the field of curve periods ([`st₀_period`](Champernowne/Core/Input.lean#L19)).

Import `Champernowne`. All names in the table are in the `Champernowne` namespace.

| Paper | Main declarations | Source |
| --- | --- | --- |
| A, simultaneous independence and linear disjointness | `theoremA_classical`, `theoremA`, `two_four`, `card_ordered` | [Independence](Champernowne/Main/Independence.lean), [normality](Champernowne/Order/Normal.lean) |
| A, periods and explicit tuples | `period_independent`, `pi_two_four_ten`, `factorial_example`, `thue_morse_example` | [Period](Champernowne/Main/Period.lean) |
| B, descent of $U$-numbers | `theoremB`, `theoremB_on`, `IsUNumber.descend` | [TheoremB](Champernowne/Values/TheoremB.lean) |
| C, prefix complexity and distance from words of linear complexity | `intersection`, `theoremC`, `liminf_criterion` | [Prefixes](Champernowne/Main/Prefixes.lean) |
| D, polynomials with moving coefficients | `FullRank.moving`, `theoremD`, `theoremD_degree` | [Moving](Champernowne/Main/Moving.lean), [DegreeBound](Champernowne/Main/DegreeBound.lean) |
| E, the rank criterion | `theoremE`, `windowRank_iff_span` | [TheoremE](Champernowne/Order/TheoremE.lean), [Span](Champernowne/Order/Span.lean) |
| Section 8, exact exponents and separation | `degree`, `old_exact`, `pi_add_moment_exact`, `oldScale_prefixes` | [Period](Champernowne/Main/Period.lean), [Exact](Champernowne/Old/Exact.lean), [Consequences](Champernowne/Old/Consequences.lean) |

[Claims.tsv](checks/Claims.tsv) gives the hypotheses, scope, references, LaTeX labels and representative declarations for 29 parts of the argument. Use [Declarations.tsv](checks/Declarations.tsv) to locate any public declaration by file and line. The index includes generated declarations.

## Inputs and scope

- The [digit field](Champernowne/Digits/Defs.lean) uses finite alphabets of algebraic numbers and algebraic arguments of absolute value strictly between zero and one. The digit words have linear factor complexity.
- [IsMahlerValue](Champernowne/Values/Basic.lean) uses a scalar equation on punctured neighbourhoods in the open unit disc. The function is analytic at zero and at the algebraic evaluation point and has algebraic Taylor coefficients. Intermediate iterates may be poles. Lean proves the [passage from a meromorphic continuation and a local equation](Champernowne/Values/Continuation.lean) and the [inclusion in the comparison field](Champernowne/Values/Mahler.lean). On the regular part of the orbit, [each jet coordinate](Champernowne/Values/Taylor.lean) is represented separately. At the original point the proof [recovers the value](Champernowne/Values/Singular.lean) in the subring of represented numbers by differentiating after clearing denominators. To relate this analytic definition to formal Mahler series with algebraic coefficients, the paper cites [Adamczewski, Bell and Smertnig, Section 3.1.2](https://doi.org/10.4171/JEMS/1244) for convergence near zero and meromorphic continuation. This cited result lies outside the formalization.
- The general forms of Theorems A–D use `ST₀ Ω`, which allows linear forms over $\Omega$ at one specified infinite place and uses coordinate forms elsewhere. [Theorem E](Champernowne/Order/TheoremE.lean#L13-L16) gives an equivalence whose second condition [quantifies over all such fields](Champernowne/Order/Criterion.lean#L10-L12).
- For the [algebraic numbers](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/OrbitProof/Orbit/Basic.lean#L21-L22) $k=\overline{\mathbb{Q}}$, the classical number-field Subspace Theorem suffices. See [Adamczewski and Bugeaud, preprint, Theorem E](https://arxiv.org/pdf/math/0511674v1#page=8). Lean specializes the [projective Subspace Theorem](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/vendor/oai/OAI/NumberTheory/Transcendence/CurvePeriods/PolynomialApproximation.lean#L17-L18) for the [field of curve periods](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/vendor/oai/OAI/NumberTheory/Transcendence/Curves/PeriodDefs.lean#L54-L56) to prove the classical cases, including the [coordinate replacements at finite places](Champernowne/Support/UnitProduct.lean#L57-L82) in Lemma 3.1.
- The two prefix bounds were known for real irrationals algebraic over the curve-period field by [twinheterodox, Corollary 4](https://hexagonmath.org/2612.06146v1). For $\Omega$ satisfying `ST₀ Ω` and $k\subseteq B_0\subseteq B$, [Theorem C](Champernowne/Main/Prefixes.lean#L16-L27) gives both bounds for every real number algebraic over $\Omega B_0\mathcal C$ and transcendental over $B_0$.
- The [exact exponent result](Champernowne/Old/Exact.lean#L36-L43) and the second separation result in Section 8 use the full [`OrbitProof.ST Ω`](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/OrbitProof/Input/Subspace.lean#L31-L38), which allows different systems of forms at all infinite places. For $B'=B\mathcal C$ and real $x\in\Omega B'\setminus B'$, we obtain $w_d(x)=d$ for every positive integer $d$. The specialization using [`periodST`](https://github.com/ixixi/relative-subspace-approximation/blob/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d/OrbitProof/Library.lean#L21-L22) for the field of curve periods [gives the exact value](Champernowne/Old/Exact.lean#L77-L95) $w_d(\pi+C_b)=d$. For $C_b$ itself Theorem B gives finiteness in each fixed degree.

## Reproduce the checks

The [toolchain](lean-toolchain) is Lean 4.35.0. The paper cites [O, Hexagon 2612.12916v1](https://hexagonmath.org/abs/2612.12916v1). The [Lake configuration](lakefile.toml) pins the earlier [OrbitProof revision `a3d8ac123c83`](https://github.com/ixixi/relative-subspace-approximation/tree/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d). The [manifest](lake-manifest.json) records all resolved revisions, including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

With Lean and Lake available, run these commands in the repository root.

```sh
lake build
lake env lean -j2 checks/Verify.lean
```

[Verify.lean](checks/Verify.lean) imports the library and issues `#check` and `#print axioms` for each of the 1,383 public declarations listed by `#print prefix Champernowne` in c04. The audit follows dependencies through imported proofs and finds no axioms beyond the three listed above.

## Typeset the paper

The source includes the figure and bibliography. The distributed PDF was built with pdfLaTeX and latexmk from TeX Live 2026.

```sh
cd paper
SOURCE_DATE_EPOCH=1798671600 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```
