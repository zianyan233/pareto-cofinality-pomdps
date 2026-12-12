# Pareto Cofinality in Partially Observable Markov Decision Processes

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25135872.svg)](https://doi.org/10.5281/zenodo.25135872)

**Yuanhongde Wang · Preprint · 13 December 2026**

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main theorem](lean/Cofinal.lean) · [Face criterion](lean/FaceTest.lean) · [Proof log](verification/lean-output.txt) · [Exact tests](verification/exact.py)

[Main and Randour, LICS 2026, article 68](https://doi.org/10.4230/LIPIcs.LICS.2026.68), §7, p. 68:23, ask which payoffs guarantee that every achievable threshold is dominated by a Pareto-optimal expected payoff. We call this **Pareto cofinality**. This is a different question from the §6 continuity and compactness extension.

## Answer

Theorem 1 gives an exact test in terms of the pure expected vectors alone. It applies to countable POMDPs, unrestricted history-dependent strategies and universally unambiguously integrable payoffs with finitely many coordinates. The criterion is per specified start.

1. Orient and shift each coordinate to make the pure table nonnegative. A profile records which coordinates are to have infinite expectations. Keep pure rows that are finite on all other coordinates.
2. Test the desired finite means by ordinary convex hull membership. On the visible face through this point, each designated infinite score must be unbounded after division by one plus distance in the finite coordinates. Distinct infinite scores may use distinct witnesses. No closure is taken.
3. Return to the original order. Use at most one successive scalar score per finite dimension to identify maximal points in a section. Remove those dominated from other sections. The resulting projected lower closures must cover the sections, as in equation (3).

Every realized vector has a countably supported implementation. The depth bound for the specified linear flags is attained even by a bounded continuous example. Real quantifier elimination decides the test when **the pure image is supplied by semialgebraic formulas**. This is not a general algorithm on payoff programs: within the two-state, scalar primitive-recursive family in Theorem 6, the index set is Σ⁰₂-complete.

## What is checked

- [Barrier](lean/Barrier.lean), [Unclosed](lean/Unclosed.lean) and [Radial](lean/Radial.lean): exact finite-dimensional barycentres, visibility and the uniform mass bound.
- [Clipping](lean/Clipping.lean), [Profile](lean/Profile.lean), [Series](lean/Series.lean), [Strata](lean/Strata.lean): clipped finite-list test, infinite geometric mixtures and restriction to the pure rows with finite selected coordinates.
- [Flags](lean/Flags.lean), [Axes](lean/Axes.lean), [Signed](lean/Signed.lean), [Cofinal](lean/Cofinal.lean): unclosed scalarization and the full cofinality equivalence for a signed nonnegative data table on a measurable space with measurable singletons.
- [Escape](lean/Escape.lean), [FaceTest](lean/FaceTest.lean): equivalence with the single-point growth test and support bound.
- [SharpFlag](lean/SharpFlag.lean), [Countdown](lean/Countdown.lean): sharp number of scores, delayed cash calculation, maximum iff boundedness, and the bounded-search reduction.

The link from POMDP payoffs to the signed nonnegative table uses the fixed-start mixed-policy correspondence and the measure argument in §3. The game encodings of examples, semialgebraic decision conclusion and computability-theoretic coding are on paper, not claims of formalized metatheory.

## Reproduce

Use Bash, Git, Python 3.10+ (standard library), elan, Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root:

```sh
sha256sum -c SHA256SUMS
bash verification/python.sh
cd lean
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' *.lean | sort -u)
lake build
cd ..
bash verification/lean.sh
```

The [Lean check](verification/lean.sh) builds all 15 modules into a fresh temporary directory with warnings as errors. It checks 45 axiom reports against the standard list (propext, Classical.choice, Quot.sound). The [Python check](verification/python-output.txt) compares strict Fourier–Motzkin elimination with exact rational vertex enumeration on 7,509 finite systems, and checks 5,913 flag orders, 81 weight comparisons and 900 bounded-search identities. Those tests are regression checks, not a substitute for the proof.

**Disclosure.** AI assistance was used in developing the argument, formal proofs, checks and manuscript. This is a preprint, not a peer-reviewed publication. Successful reproduction does not establish priority.
