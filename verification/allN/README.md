# Computational all-scale candidate: 0.758076596813

The [paper](../../paper/CompositeBound.pdf) gives the explicit all-N mathematical transfer for the nine component ordered interval construction. Let D(N) be the maximum size of a square-difference-free subset of [1,N]. The candidate proof concludes D(N)≥N^alpha/Q for a fixed finite Q, alpha=758076596813/10^12. This is an unrefereed computational proof candidate, not an end-to-end Lean theorem. The previous v2.1 finite checks and references remain preserved. No independently confirmed review or marker removal claimed.

## What to rerun

The reference geometry was independently checked with exact integer arithmetic, then the exact nine-component rational budget was recomputed. The reference span is 999999999998468110 (not the original grouped table's span). The author-generated raw export is tied to SHA-256 7b85c5aceef474571cbe40732413b54f5941e5576f238a793c583dba657e1d3e; the independently generated histogram hash is 0530662a5b91abce284569e6288a722ed460bba16fcfce9247cb59e5c5440f09. The reference generator and base schedule are third-party material, so they are **not redistributed here**. Retrieve them at their pinned public source; see [REGENERATION.md](REGENERATION.md) for hash checks, exact export field layout, and the additive output-only instrumentation recipe. The generator proposes numerical widths; its floating guidance is not used as proof. Platform differences can produce a different schedule; it is not the pinned witness unless its hash agrees.

Run Python 3.12+, GNU C++20 compiler, with actual independently obtained base schedule and exported intervals. Do not use Python -O. From repository root:

```sh
python3 -B verification/allN/verify_allN.py --base /path/q437_base_opt.txt --intervals /path/q437_exact_intervals.bin --reference --output /path/allN-report.json
```

The reference replay checks every input length and hash, runs independent C++ geometry checkers for the base and 13,286,025 doubled intervals (including every relevant order constraint), constructs the histogram itself, reruns the independent full-depth q215 Python path sweep in both directions (24,137,569 words each), checks the exact binary geometry and moment, then all nine strict arithmetic margins, plus planted higher exponent and altered multiplicity controls. The output can be compared to `refined_exact_budget_results.json` for the exact reference certificate. Without `--reference` the tool checks an alternative actual schedule against the same candidate exponent; acceptance is contingent on all geometry and strict margins actually passing, not a floating objective or historical histogram match. The script creates a disposable working directory and leaves originals unchanged.

The [paper](../../paper/CompositeBound.tex) gives the all-N argument, including finite stopping-length selection, CRT, first-difference p-adic edge transfer, rank reversal and interpolation. Prior local Lean arithmetic results are not claimed to prove the composite geometry or entire asymptotic result. CI inherited from v2.1 checks the finite published source and binary component, not a complete generated doubled schedule. A reviewer should run the full replay above and assess the mathematical transfer. All data and references are credited; no Palomar registration of this entire bound has been obtained.

Reference portable replay completed on 24 December 2026, with both full forward/backward q215 spans, all doubled geometry checks, all nine strict margins, and both planted failures. See portable-reference-replay.json. This is author-side computational replay, not an independent human confirmation.
