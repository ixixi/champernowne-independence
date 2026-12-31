# Algebraic independence of Champernowne constants over fields of digit and Mahler values

YURI ODAGIRI · Preprint c04 · 31 December 2026

[Hexagon 2612.12991v1](https://hexagonmath.org/abs/2612.12991v1) · [Zenodo archive](https://doi.org/10.5281/zenodo.25823126) · [c04 source](https://github.com/ixixi/champernowne-independence/tree/dd3f9c044ee6bdd2642260c9a140434fc9b38266)

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean library](Champernowne.lean) · [Results and proofs](checks/Claims.tsv)

Concatenate the positive integers in base $b$ after the radix point to obtain $C_b$. The family of all $C_b$ for integer $b\ge 2$ is algebraically independent over the compositum of the digit and Mahler fields defined in the paper. In particular, the result includes bases two and four. The proof keeps relations between the bases and uses the poles of rational functions to distinguish contributions that have the same exponential rate.

The larger family in Theorem A includes the moments indexed by nonnegative integer powers and a continuum of normal numbers in each base. For each digit length we can list the integers in ascending or descending order, keeping the digits within each integer intact. In the presence of all the moments, Theorem E characterizes the choices of orderings for which the moving lower bound holds. At each base, for each finite selection of distinct mask labels, there must be a window length such that the selected columns and the column of ones are linearly independent on every sufficiently late window of that length. Distinct labels may carry identical masks.

## Palomar comparison

[Challenge](PalomarCH/Challenge.lean) imports Mathlib and gives the statements and definitions. [Solution](PalomarCH/Solution.lean) proves the same statements from the library. The [Comparator configuration](comparator.json) selects the following seven theorems in the `PalomarCH` namespace. The [metadata](formalization.yaml) gives the source of each statement and the review history.

Let $k$ be the field of algebraic numbers in $\mathbb C$ and let $DM$ be the compositum of the two fields described under [Inputs and scope](#inputs-and-scope). For each integer $b\ge 2$, let $D_b(m)$ count the digits needed to write $1,\dots,m$ in base $b$. Take all moments

$$C_{b,r}=\sum_{m\ge 1}m^r b^{-D_b(m)},\qquad r=0,1,\ldots.$$

Thus $C_{b,1}=C_b$. A mask is a binary sequence whose bit at length $j\ge 1$ selects increasing (0) or decreasing (1) order. Bit zero is unused. To code an infinite binary sequence $x$, list the $j$-digit integers in decreasing order precisely when the exponent of two in $j$, written in binary, is a leading 1 followed by a nonempty prefix of $x$. The coded family includes every moment and one such ordering for every pair $(b,x)$.

| Compared theorem | Statement | Library proof in `Champernowne` |
| --- | --- | --- |
| `classical_independence` | The coded family is algebraically independent over $DM$ across all bases at once. | `theoremA_classical` |
| `with_pi` | Adjoining $\pi$ to the family preserves this independence over $DM$. | `pi_independent` |
| `pi_two_four_ten` | In particular, $(\pi,C_2,C_4,C_{10})$ is algebraically independent over $DM$. | `pi_two_four_ten` |
| `factorial_example` | $(\pi,\Lambda,C_2,C_4,C_{10})$ is algebraically independent over $k$, where $\Lambda=\sum_{n\ge1}10^{-n!}$. | `factorial_example` |
| `thue_morse_example` | $(\theta,\pi,C_2,C_4)$ is algebraically independent over $k$. The binary digits of $\theta$ after the radix point are the parities of the binary digit sums of $0,1,2,\ldots$. | `thue_morse_example` |
| `normal_orderings` | Every mask gives a number normal in its own base $b$. Each word of length $h\ge1$ has limiting frequency $b^{-h}$, counting overlapping occurrences. | `Ordering.ordered_normal` |
| `order_criterion` | For arbitrary labelled masks, the three conditions below are equivalent. | `theoremE` |

**The arithmetic criterion.** Retain all moments at every base and allow any collection of mask labels at each base, including the empty collection. These are conditions 1, 3 and 4 of Theorem E.

- **Window rank.** For each base and each finite selection of distinct mask labels, choose a width $L\ge1$. In every sufficiently late window of $L$ consecutive lengths, the selected mask columns together with the column of ones must be linearly independent over $\mathbb Q$. Lean excludes nonzero integer relations among these columns. Clearing denominators gives the [equivalence with the rational rank test](Champernowne/Order/Span.lean). Repeated masks with distinct labels fail this test.
- **Polynomial bound.** For every finite tuple $z$ of distinctly labelled entries and every integer $d\ge1$ there are $c>0$ and a positive integer $A$ with $|P(z)|\ge cH(P)^{-A}$ for every nonzero integer polynomial of total degree at most $d$. Here $H(P)$ is the largest absolute coefficient, so rounding a positive exponent up preserves the bound.
- **Linear combinations.** Each rational linear combination of a finite tuple of distinctly labelled entries, with coefficients not all zero, is irrational and is not a Liouville number.

The two arithmetic conditions may mix bases. Normality alone imposes no rank condition. The comparison omits the general auxiliary field, linear disjointness and cardinality statements in Theorem A, Theorems B–D, Section 8, and the moving bound and failure witness in Theorem E. The library uses the moving bound in the proofs. The guide below covers the full paper.

### How the proofs fit together

The guide in [Claims.tsv](checks/Claims.tsv) follows the proof dependencies. Theorem D bounds polynomial values when the coefficients vary. A failure of that estimate would yield a formal relation by the Subspace Theorem argument of Sections 3 and 5. In Section 4 the first possible pole distinguishes terms even when their exponential rates agree. Section 6 puts both coefficient fields into a common approximation field. This gives the classical part of Theorem A. Taking powers of $\pi$ as the independent scalars in Theorem D gives the larger family. The two extra constants in the examples are each transcendental over $k$ and belong to the approximation field. The examples use them one at a time.

Normality follows separately by counting exceptional words within each digit length. In Theorem E the [proof of the implication from rank](Champernowne/Main/Moving.lean) uses the moving bound. The [remaining implications](Champernowne/Order/Criterion.lean) pass to integer polynomials and then to linear combinations. If rank fails, long deficient windows yield a rational or Liouville combination using the affected masks and the first two moments at that base.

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
- [IsMahlerValue](Champernowne/Values/Basic.lean) uses a scalar equation on punctured neighbourhoods in the open unit disc. The function is analytic at zero and at the algebraic evaluation point and has algebraic Taylor coefficients. Intermediate iterates may be poles. Lean proves the [passage from a meromorphic continuation and a local equation](Champernowne/Values/Continuation.lean) and the [inclusion in the comparison field](Champernowne/Values/Mahler.lean). On the regular part of the orbit, [each jet coordinate](Champernowne/Values/Taylor.lean) is represented separately. At the original point the proof [recovers the value](Champernowne/Values/Singular.lean) in the subring of represented numbers by differentiating after clearing denominators. The general existence of a convergent germ and a meromorphic continuation for an algebraic-coefficient formal Mahler series is a cited result of [Adamczewski, Bell and Smertnig, Section 3.1.2](https://doi.org/10.4171/JEMS/1244).
- The [single-place hypothesis](Champernowne/Support/Input.lean) `ST₀ Ω` allows coefficients in the larger field at one specified infinite place. Over the algebraic numbers the mathematical argument uses the classical number-field Subspace Theorem. See [Adamczewski and Bugeaud, preprint, Theorem E](https://arxiv.org/pdf/math/0511674v1#page=8) for a formulation allowing algebraic coefficients. The Lean proof obtains the classical inputs by specializing the available projective theorem for curve periods. The same dependency supplies the curve-period applications.
- The two prefix bounds were known for real irrationals algebraic over the curve-period field by [twinheterodox, Corollary 4](https://hexagonmath.org/2612.06146v1). Theorem C allows real numbers algebraic over $\Omega B_0\mathcal C$ and transcendental over $B_0$.
- The exact exponent result in Section 8 uses the full `OrbitProof.ST Ω`. It applies to real elements of $\Omega B'$ outside $B'$, where $B'=B\mathcal C$. In particular, $w_d(\pi+C_b)=d$ for every positive integer $d$. For $C_b$ itself Theorem B gives finiteness in each fixed degree.

## Reproduce the checks

The [toolchain](lean-toolchain) is Lean 4.35.0. The paper cites [O, Hexagon 2612.12916v1](https://hexagonmath.org/abs/2612.12916v1). The [Lake configuration](lakefile.toml) pins the earlier [OrbitProof revision `a3d8ac123c83`](https://github.com/ixixi/relative-subspace-approximation/tree/a3d8ac123c83fcae49d7524f7ec7c246ab777c5d). The [manifest](lake-manifest.json) records all resolved revisions, including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

With Lean and Lake available, run these commands in the repository root.

```sh
lake build
lake env lean -j2 checks/Verify.lean
```

[Verify.lean](checks/Verify.lean) imports the library and issues `#check` and `#print axioms` for each of the 1,383 public declarations listed by `#print prefix Champernowne` in c04. Their transitive axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`.

Build the two comparison modules separately from the library checks above.

```sh
lake build PalomarCH.Challenge PalomarCH.Solution
```

Each of the seven statements in the Challenge has a deliberate `sorry`. The Solution imports the proofs independently. Both modules declare the same names, so inspect them in separate Lean sessions. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. Local compilation checks elaboration. For the declaration comparison and independent checks, the [preflight workflow](.github/workflows/palomar-preflight.yml) uses [Palomar's full workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/.github/workflows/submission.yml) with the root [comparator.json](comparator.json).

## Typeset the paper

The source includes the figure and bibliography. The distributed PDF was built with pdfLaTeX and latexmk from TeX Live 2026.

```sh
cd paper
SOURCE_DATE_EPOCH=1798671600 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Credits and licenses

YURI ODAGIRI directed the project and is responsible for the formalization. AI systems generated most of the work. OpenAI Codex agents developed the mathematical arguments, prepared the manuscript and comparison files, and implemented and checked the Lean proofs. OpenAI ChatGPT reviewed an earlier manuscript. YURI ODAGIRI checked and understood some parts of the work. Only AI agents reviewed the Lean code.

The project's own code and comparison files are under [Apache-2.0](LICENSE). The paper and LaTeX source are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [notices and credits](THIRD_PARTY_NOTICES.md) for the adapted material and dependencies.
