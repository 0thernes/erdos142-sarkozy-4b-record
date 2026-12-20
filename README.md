# Furstenberg–Sárközy candidate exponent 0.7580764741243

This study checks finite inputs and a rational budget for the candidate lower bound

$$C_{4b} \ge \frac{7580764741243}{10000000000000} = 0.7580764741243^*$$

for the Furstenberg–Sárközy square-difference-free exponent (Terence Tao's [`optimizationproblems` `4b`](https://teorth.github.io/optimizationproblems/constants/4b.html)), with the following differences from fixed reference values.
- `[Tir2026-4b]` ($0.7580764655425^*$) by `$+8.582e-09$` (`~3,433x` larger than `[Tir2026-4b]`'s `$+2.5 \times 10^{-12}$` margin over `[Chen2026]`),
- `[Chen2026]` ($0.75807646554^*$) by `$+8.584e-09$`,
- `[Nutz2026]` ($0.7580758319355759^*$) by `$+6.422e-07$`.

## Key Mathematical Improvements

Building directly on Eric Naslund's nine-component capacity architecture (`naslund-5a83f417.tex`), Lejun Chen's doubled `(19, 23)` interleaved chord schedule (`nested_goal_interleaved_chords.txt.gz`, [Udkam/ruzsa-square-difference-research@0f1d727](https://github.com/Udkam/ruzsa-square-difference-research/tree/0f1d727226faf2e2922d5e8f5a22d21046144410)), and Nakul Tiruviluamala's AST-zero-float `$2^{160}$`-scale exact verification methodology (`theslyprofessor/sarkozy-c4b@08fa054`), this release introduces two strictly stronger exact components:

1. **Depth-6 Kikuchi–Markov Schedule on $(5, 43)$ ($17^6 = 24,137,569$ words):**
   - Previous records (`[Nas2026b]`, `[Chen2026]`, `[Tir2026-4b]`) used a single depth-3 $(5, 43)$ schedule ($17^3 = 4,913$ words) under a 1D monotone warp (`f_{5,43} \approx 0.02649537264`).
   - We first solve the exact unrestricted free-interval concave optimization problem on $K_{17}^2$ ($289$ words) and $K_{17}^3$ ($4,913$ words) via sparse log-barrier Newton, then lift to a depth-6 Markov-factored integer schedule $w_6(a_1,\dots,a_6) = W_3[a_1,a_2,a_3] R[a_2,a_3,a_4] R[a_3,a_4,a_5] R[a_4,a_5,a_6]$ (`q215_kikuchi_d6.json`, 115 KB).
   - Because $K_{17} \subset \mathbb{Z}_5 \times \mathbb{Z}_{43}$ is strictly acyclic and has **zero same-mod-43 directed edges** (formally proved in Lean 4 `Sarkozy4bRecord.k17_zero_same_mod43_edges`), the exact integer longest path $L_6$ over all $17^6 = 24,137,569$ words reduces to a 25-line exact recursive mod-5 sweep (`~13s` in pure stdlib Python `int` arithmetic, cross-checked to exact integer equality against $O(n^2)$ brute-force `incoming()` at $d = 1, 2, 3$).
   - Scaling $M_R = \max R$ and $M_W = L_6 / M_R^3$ places every factor strictly in $(0, 1]$, allowing exact outward-rounded `$2^{160}$` moment summation across all $24,137,569$ words via exact integer transfer-matrix contraction (`~0.08s`), boosting $f_{5,43}$ from `$0.02649537264$` to `$0.0264956657+$` (`+2.93e-7`).
2. **Depth-28 Binary First-Return Dictionary ($392$ leaves, `49,061` directed 2-adic edges):**
   - Unrolls Naslund's pinned binary return automaton from depth 23 ($317$ leaves) to depth 28 ($392$ leaves, verifying `actual == known`, `remaining == remaining1`, and `len(known1) > len(known)`) and solves the exact concave interval-packing optimum via sparse log-barrier Newton, quantized to exact rational intervals (`binary-return-d28.json`).

## Independent Verification & Honest Scope Boundary

- **Pure Python AST-zero-float verifier (`verify_c4b_record.py`):**
  ```bash
  sha256sum -c CHECKSUMS.sha256
  python3 verify_c4b_record.py
  ```
  Independently checks `0` AST float violations (zero float literals/calls, zero `math`/`numpy` imports), all file SHA-256s, all 6 Paley chains, exact $d=1,2,3$ sweep equivalence, the full $24,137,569$-word $d=6$ exact integer sweep, the pinned $(19,23)$ chord moment, the $392$-leaf / `49,061`-edge depth-28 binary dictionary, exact `$2^{160}$`-scale outward-rounded log/power inequalities, strict budget surplus `1183/250000000000000 > 0`, and rejects `7/7` planted-error negative controls.
- **Zero-Mathlib Lean 4.36.0 (`lean/Sarkozy4bRecord.lean`, `lean/VerifyAxioms.lean`):**
  ```bash
  cd lean && lake build && python3 -I -B check_reports.py && lake env leanchecker --fresh Sarkozy4bRecord
  ```
  Formally certifies in the pure Lean 4 kernel (`0 sorry`, `0 native_decide`, zero axioms `[]` on all theorems) all 6 Paley chains, `K17` acyclicity & zero-same-mod-43 structural theorem, the exact nine-component budget surplus, and strict dominance over `[Tir2026-4b]`, `[Chen2026]`, and `[Nutz2026]`. The `$2^{160}$`-scale transcendental/sweep verification resides in `verify_c4b_record.py`, not inside Lean.

## Attribution & AI-Assistance Disclosure

- **Author:** Alexander Stephen Donahue (`0thernes`, ORCID `0009-0006-8168-9648`, 0thernes LLC, Spokane, WA, USA).
- **Upstream credits:** Eric Naslund (`naslund-5a83f417.tex`), Lejun Chen (`nested_goal_interleaved_chords.txt.gz`, Apache-2.0), Nakul Tiruviluamala (`sarkozy-c4b`, exact `$2^{160}$` AST-zero-float verifier pattern).
- **AI-assistance disclosure:** Prepared with AI assistance (Google DeepMind Antigravity) for optimization exploration, code generation, and Lean 4 formalization under the author's full verification and responsibility. The verification code and the Lean companion share numerical inputs. The construction and its application to an asymptotic exponent remain subject to review.


## Interpreting the verification

The [Lean replay](lean/check_reports.py) compares all 15 named queries with
[their output](lean/AXIOMS_OUTPUT.txt), checks the compiler exit code and
requires a placeholder proof to fail for its intended reason. Six invalid
transcripts test missing, duplicated, reordered and corrupted results.
The workflow checks file digests before running the finite verifier.

The identity $17^6=24{,}137{,}569$ specifies the size of the search.
Its Lean proof does not execute that search. The numerical sweep and analytic
estimates run in Python. Neither a passing workflow nor the comparison with
earlier values certifies novelty, peer review or a solution of Erdős #142.
