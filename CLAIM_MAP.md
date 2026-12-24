# Claim map: v2.2 computational candidate

| Claim | Evidence | Verification boundary |
|---|---|---|
| Depth-six (5,43) ordered intervals | `verification/allN/sweep215.py` | Actual full forward and reverse exact independent replay; kernel proof of final scalar not claimed. |
| Doubled (19,23) regenerated intervals and moment | `verification/allN/doubled437_verify.cpp`, pinned source and reference hashes | Independent full exact geometry and reconstructed histogram; no third-party source rehosted; regeneration may differ. |
| Actual nine-component budget at 0.758076596813 | `verification/allN/refined_candidate.json`, `refined_exact_budget_results.json`, portable replay | Positive nine margins with 93/10^15 budget surplus. |
| All-N finite stopping, CRT and rank reversal | `paper/CompositeBound.tex` / PDF | Complete prose mathematical transfer with finite computational inputs; independent referee and end-to-end Lean work remain open. |
| Stronger candidate vs full constant | Candidate lower bound, not exact constant | Starred/unrefereed, no marker removal or claimed priority. |

## Historical v2.1 claim map
# Claim map: v2.1.0 source revision

| Statement | Evidence | Status |
|---|---|---|
| Strict nine-component rational surplus at alpha = 7580765968129/10^13 | c4b_cert.json; Sarkozy4bRecord.lean; verify_c4b_record.py | Finite arithmetic, verified |
| Binary dictionary pair geometry | verification/binary_bridge.py | 392 leaves, 49,061 directed precedence edges; independent finite replay |
| Binary normalized moment greater than one | verification/binary_bridge.py, binary_bridge_results.json | Exact rational outward enclosure; checked independently |
| Strict moment in a common finite base-4 word length | BinaryReturnCrossing.lean; paper/BinaryReturnBridge.pdf | Arithmetic theorem in Lean; prefix and analytic transfer argued in prose |
| Six prime-chain data and depth-six (5,43) sweep | verify_c4b_record.py and pinned data | Computational checks; independent full depth-six replay remains open |
| Doubled (19,23) grouped chord moment | chords_437_v2.txt.gz and verify_c4b_record.py | Arithmetic checks only; schedule feasibility remains an upstream dependency |
| Full interval-moment CRT instantiation and all-N lower bound at alpha | Not proved in this revision | Open |
| Optimality of alpha, mathematical priority, peer review, solution of Erdos #142 | Not claimed | Open / unestablished |

The exact public competition comparator is not the object of the theorem: these are
fixed rational thresholds in the certificate. As of 24 December 2026, the
[upstream table](https://github.com/teorth/optimizationproblems/blob/main/constants/4b.md)
listed the starred candidate 0.758076588229 by Nakul Tiruviluamala; it also listed
Naslund's unstarred lower fraction 473797394875551/625000000000000 =
0.7580758318008816 (display truncated to 0.7580758). This revision does not ask
the table maintainers to replace either row. Its contribution is the finite
binary bridge and evidence, rather than a new global record.
