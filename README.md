# Computational all-N square-difference-free lower-bound candidate (v2.2 source)

**Candidate (unrefereed; not an end-to-end Lean result):** α = 0.758076596813, exact fraction 758076596813/10^12. The [all-N paper](paper/CompositeBound.pdf) derives D(N)≥N^α/Q for a fixed finite Q, using independently checked composite schedules and exact rational budgets. The earlier v2.1 finite-evidence gap is addressed by the new actual doubled (19,23) interval replay and complete written interval-moment-to-integer transfer. [Reproduction instructions, source checks and scope](verification/allN/README.md). The reference source includes only our independent verification code and result receipts; retrieve the pinned third-party generator and base data from their credited source. No claim of a Lean theorem for the full bound, peer review, registry acceptance, or optimality.

The remainder of this README reproduces the historical v2.1 evidence and its limitations. Those historical statements refer to v2.1, not the new computational candidate above; no prior source or result has been overwritten.

# Finite checks for a candidate square-difference-free exponent (v2.1.0 source revision)

[Research note (PDF)](paper/FiniteChecks.pdf) · [LaTeX](paper/FiniteChecks.tex) · [Lean declarations](lean/Sarkozy4bRecord.lean) · [Numerical verifier](verify_c4b_record.py) · [Certificate](c4b_cert.json)

Let $D(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ with no positive square difference. This repository studies an upgraded candidate exponent for the [Furstenberg–Sárközy problem](https://teorth.github.io/optimizationproblems/constants/4b.html),

$$\alpha=\frac{7580765968129}{10^{13}}=0.7580765968129.$$

Version **2.0.0** combines our depth-6 $(5,43)$ Kikuchi–Markov word sweep ($17^6 = 24{,}137{,}569$ words) and depth-28 binary first-return dictionary ($392$ leaves, $49{,}061$ directed 2-adic constraints) with the globally optimized doubled $(19,23)$ grouped chord table `chords_437_v2.txt.gz` (attributed to Nakul Tiruviluamala `[Tir2026-4b-v2]`, building on Lejun Chen `[Chen2026]` and Eric Naslund `[Nas2026b]`). The checked facts include a positive surplus of nine rational weights and a finite computation on $17^6$ words. **The asymptotic lower bound remains unproved here.** Applying the capacity construction requires additional mathematical work. The evidence gives no resolution of Erdős #142, claim of priority, or certification of an optimization maximum.

## New in v2.1.0: binary return bridge

[Companion note (PDF)](paper/BinaryReturnBridge.pdf) · [LaTeX](paper/BinaryReturnBridge.tex) · [Claim map](CLAIM_MAP.md) · [Lean](lean/BinaryReturnCrossing.lean) · [Independent numerical replay](verification/binary_bridge.py)

This revision does **not** change the candidate exponent or claim an improved established bound. It supplies an independent exact arithmetic and finite geometry replay of the binary component, plus a general Lean theorem proving strict mass crossing in a finite equal-length word bucket. The concrete 28-bin mass table is checked against the independent replay.

- 392 leaves, 153,272 distinct directed pairs, 49,061 precedence edges, 3,968 direct modular-square checks at shallow depths, three rejected negative controls.
- Lower normalized return mass exceeds one by at least 1694265160200129663062904 / 2^128.
- The Lean theorem `ReturnCode.fixed_length_crossing` formalizes weighted words, exact length partition, mass conservation, and the resulting strict crossing; `ReturnCode.binaryD28_fixed_length_crossing` instantiates the 28 integer lower mass bins. Standard axioms only and no placeholders. The analytic enclosures and residue geometry are independently checked or proved in the companion note, not by these Lean declarations.
- A finite search excludes 56 omitted primes p = 3 mod 4 through 709 from contributing a positive equal-width single-chain budget at the candidate exponent. It does not exclude composite alphabets or alternative interval schedules.

The doubled (19,23) schedule, the depth-six (5,43) complete independent sweep, and the full interval-moment CRT instantiation still need additional verification/formalization. In particular, the nine-budget surplus is not itself a proof of a lower bound for integer square-difference-free sets. Earlier [v2.0.0](https://github.com/0thernes/erdos142-sarkozy-4b-record/tree/8690942b39e473644168002ab7a9728642312319) remains preserved.

## Evidence and limits

| Part | What the replay checks | Scope |
|---|---|---|
| [Lean 4.36.0](lean/Sarkozy4bRecord.lean) | Six ordered residue chains, their lengths, the 17-letter kernel size and edge properties, $17^6=24{,}137{,}569$, a strict rational budget inequality and five fixed comparisons | The [17 declaration reports](lean/AXIOMS_OUTPUT.txt) have no axiom dependencies. The cardinality theorem counts words. |
| [Depth-six weights](q215_kikuchi_d6.json) | Python checks direct versus recursive path maxima at depths 1, 2 and 3, then computes the full depth-six maximum recursively. It checks a factored moment lower bound. | There is no second depth-six implementation. The supplied weights need only be feasible for these tests. |
| [Grouped chords](chords_437_v2.txt.gz) | Python checks interval and weight bounds, total multiplicity $3645^2$ and the moment of a concavity bound. | Reconstructing the underlying schedule and justifying its rows are upstream dependencies (credited to Tiruviluamala / Chen). |
| [Binary dictionary](binary-return-d28.json) | Python compares stops through depth 28 of the supplied automaton, checks 392 leaves, 49,061 directed interval constraints and a return moment. | Depth 29 adds stops. The finite test does not exhaust an infinite tree. |

The rational comparisons use the fixed numbers `0.758076588229` (`[Tir2026-4b-v2]`), `0.7580764741243` (v1.0.0), `0.7580764655425`, `0.75807646554`, and `0.7580758319355759` embedded in the Lean source. They do not establish priority or referee status. The Python verifier and Lean file share inputs. The numerical checks use integers and fractions with outward rounding at scale $2^{160}$. The AST test checks selected floating-point syntax and imports.

## Replay

Use a clean checkout of the revision being cited, with Python 3.12+, GNU Coreutils and Lean via elan. Run these commands from the repository root, stopping on any failure.

~~~bash
set -eu
sha256sum --strict -c CHECKSUMS.sha256
python3 -I -B verify_c4b_record.py
python3 -I -B verification/binary_bridge.py
python3 -B verification/paley_omitted.py
cd lean
lake build
python3 -I -B check_reports.py
lake env leanchecker --fresh Sarkozy4bRecord
lake env leanchecker --fresh BinaryReturnCrossing
~~~

Expected numerical results include the exact largest path weight
~~~
1000000014629546798274553148179668593860329669955
~~~
and the surplus $3529/10^{15}$. All 14 negative controls must fail with the expected diagnostics. These include shifting part of the prime-3 allocation into a fictitious tenth budget, printing a decimal inconsistent with the fraction, and providing malformed JSON. Run the Python checks without optimized mode (`-O`); the independent replay uses assertions as checks. The [Lean replay](lean/check_reports.py) now checks 20 declaration reports, including three binary-crossing reports, and rejects six damaged transcripts and a proof containing a placeholder. A successful run checks the stated finite claims under the supplied inputs.

To rebuild the accompanying note separately, install Tectonic and run the following command from the root.

~~~bash
mkdir -p build
tectonic -X compile --untrusted --outdir build paper/FiniteChecks.tex
~~~

The manuscript build is separate from the hosted arithmetic and Lean workflow. The manifest covers the committed PDF. A recompiled PDF may contain different metadata.

## Provenance

Alexander Stephen Donahue ([ORCID](https://orcid.org/0009-0006-8168-9648)) is the named author of this project. Use the exact commit with [CITATION.cff](CITATION.cff). The [v1.0.0 archive](https://github.com/0thernes/erdos142-sarkozy-4b-record/releases/tag/v1.0.0) preserves the earlier `0.7580764741243` revision.

- Eric Naslund wrote the separate [upstream manuscript and embedded data](naslund-5a83f417.tex), distributed under Apache-2.0. The checker reads its archived kernel, chains and automaton.
- The doubled $(19,23)$ construction is attributed to [Lejun Chen's interleaved schedule](https://github.com/Udkam/ruzsa-square-difference-research/tree/0f1d727226faf2e2922d5e8f5a22d21046144410).
- The globally optimized doubled $(19,23)$ grouped chord table `chords_437_v2.txt.gz` and the exact $2^{160}$-scale arithmetic verifier design are attributed to [Nakul Tiruviluamala's sarkozy-c4b repository](https://github.com/theslyprofessor/sarkozy-c4b) (`[Tir2026-4b-v2]`).
- The project records assistance from Google DeepMind Antigravity with exploration, code and formalization. OpenAI Codex assisted with the v1.0.0 note, verification controls and replay. OpenAI Dot assisted with the v2.1.0 binary geometry replay, independent rational arithmetic checker and Lean weighted-length extraction proof. This research note makes no claim of peer review.
