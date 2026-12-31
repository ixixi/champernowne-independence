# Algebraic independence of Champernowne constants over fields of digit and Mahler values

YURI ODAGIRI · Preprint c01 · 31 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean library](Champernowne.lean) · [Results and proofs](checks/Claims.tsv)

Concatenate the positive integers in base $b$ after the radix point to obtain $C_b$. The family of all $C_b$ for integer $b\ge 2$ is algebraically independent over the compositum of the digit and Mahler fields defined in the paper. In particular, the result includes bases two and four. The proof keeps relations between the bases and uses the poles of rational functions to distinguish contributions that have the same exponential rate.

The larger family in Theorem A includes all moments and a continuum of normal numbers at each base obtained by reversing selected blocks of equal digit length. Theorem E characterizes the choices of reversals for which the moving lower bound holds.

## Where to start in Lean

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
- [IsMahlerValue](Champernowne/Values/Basic.lean) uses a scalar equation on punctured neighbourhoods in the open unit disc. The function is analytic at zero and at the algebraic evaluation point and has algebraic Taylor coefficients. Intermediate iterates may be poles. Lean proves the [passage from a meromorphic continuation and a local equation](Champernowne/Values/Continuation.lean) and the [inclusion in the comparison field](Champernowne/Values/Mahler.lean). The general existence of a convergent germ and a meromorphic continuation for an algebraic-coefficient formal Mahler series is a cited result of [Adamczewski, Bell and Smertnig, Section 3.1.2](https://doi.org/10.4171/JEMS/1244).
- The [single-place hypothesis](Champernowne/Support/Input.lean) `ST₀ Ω` allows coefficients in the larger field at one specified infinite place. For the algebraic numbers the mathematical argument uses the classical number-field Subspace Theorem. The Lean proof obtains the classical inputs by specializing the available projective theorem for curve periods. The same dependency supplies the curve-period applications.
- The exact exponent result in Section 8 uses the full `OrbitProof.ST Ω`. It applies to real elements of $\Omega B'$ outside $B'$, where $B'=B\mathcal C$. In particular, $w_d(\pi+C_b)=d$ for every positive integer $d$. For $C_b$ itself Theorem B gives finiteness in each fixed degree.

## Reproduce the checks

The [toolchain](lean-toolchain) is Lean 4.35.0. The [Lake configuration](lakefile.toml) pins [OrbitProof](https://github.com/ixixi/relative-subspace-approximation/tree/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d). The [manifest](lake-manifest.json) records all resolved revisions, including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

With Lean and Lake available, run these commands in the repository root.

```sh
lake build
lake env lean -j2 checks/Verify.lean
```

[Verify.lean](checks/Verify.lean) imports the library and issues `#check` and `#print axioms` for each of the 1,383 public declarations listed by `#print prefix Champernowne` in c01. Their transitive axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Typeset the paper

The source includes the figure and bibliography. The distributed PDF was built with pdfLaTeX and latexmk from TeX Live 2026.

```sh
cd paper
SOURCE_DATE_EPOCH=1798671600 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```
