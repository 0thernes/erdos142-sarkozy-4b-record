#!/usr/bin/env python3
"""
Finite checks for a candidate Furstenberg-Sarkozy exponent.

Independently checks in pure Python stdlib (int + Fraction only, zero float literals/calls,
zero math/numpy import):
  1. SHA-256 integrity of all pinned input files and the embedded Naslund archive,
  2. All 6 Paley prime chains (3, 7, 11, 31, 59, 103) and their exact 2^160 log inequalities,
  3. (5, 43) Depth-6 Kikuchi-Markov schedule (17^6 = 24,137,569 words):
       - Verifies the 17-point kernel K_17 matches Naslund's pinned q215-depth3-product.json,
       - Verifies K_17 is strictly acyclic in topological order and has zero same-mod-43 edges,
       - Cross-checks the recursive mod-5 longest-path sweep against brute-force incoming() at d=1,2,3
         (exact integer equality),
       - Runs the exact integer recursive mod-5 sweep over all 17^6 = 24,137,569 words to certify
         the exact longest path L_6,
       - Computes the outward-rounded 2^160 lower bound for sum_{w in K_17^6} (width(w)/L_6)^f
         via exact factored rational matrix multiplication (all factors strictly in (0, 1]),
  4. Outward-rounded concavity chord lower bound for the doubled (19, 23) DAG (13,286,025 words,
     pinned unmodified from Chen [2026] / Tiruviluamala [2026]),
  5. Dictionary completeness and all directed 2-adic constraints for the 392-leaf depth-28
     binary first-return dictionary and exact 2^160 binary return moment > 1,
  6. Strict rational budget inequality sum(f_m) > alpha,
  7. Negative controls with expected diagnostics and an AST check for floating-point syntax.

The grouped chords are supplied data. This script does not reconstruct their schedule
or establish the transfer from finite components to square-difference-free sets.
"""

import ast
import base64
import copy
import gzip
import hashlib
import io
import json
import os
import re
import sys
import zipfile
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache

if not __debug__:
    raise RuntimeError("Assertions (-O disabled) are required for exact verification.")

SCALE = 1 << 160
PRIMES = (3, 7, 11, 31, 59, 103)
COMPONENTS = {str(p) for p in PRIMES} | {"5,43", "19,23", "binary"}
INPUTS = {
    "source": "naslund-5a83f417.tex",
    "kikuchi_215": "q215_kikuchi_d6.json",
    "chords_437_gz": "nested_goal_interleaved_chords.txt.gz",
    "binary_cert": "binary-return-d28.json",
}


def unique_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON key {k}")
        obj[k] = v
    return obj


def reject_number(token):
    raise ValueError("Non-integer JSON number " + token)


def load_certificate(raw):
    obj = json.loads(raw, object_pairs_hook=unique_keys,
                     parse_float=reject_number, parse_constant=reject_number)
    validate_certificate(obj)
    return obj


def validate_certificate(cert):
    """Check the fixed model and file paths before reading any declared inputs."""
    fields = {"alpha", "alpha_decimal", "budget_den", "budgets_num", "binary_depth",
              "binary_leaves", "binary_edges", "naslund_archive_sha256", "files"}
    if type(cert) is not dict or set(cert) != fields:
        raise ValueError("Unexpected certificate fields")
    pair = cert["alpha"]
    if (type(pair) is not list or len(pair) != 2 or any(type(n) is not int for n in pair)
            or not (0 < pair[0] < pair[1] < 2 * pair[0])):
        raise ValueError("Expected rational exponent strictly between 1/2 and 1")
    decimal = cert["alpha_decimal"]
    if (type(decimal) is not str or not re.fullmatch(r"0\.[0-9]+", decimal)
            or Fraction(decimal) != rat(pair)):
        raise ValueError("Exponent decimal differs from rational")
    den, nums = cert["budget_den"], cert["budgets_num"]
    if type(nums) is not dict or set(nums) != COMPONENTS:
        raise ValueError("Expected exactly nine named budgets")
    if (type(den) is not int or den <= 0
            or any(type(n) is not int or not 0 < n < den for n in nums.values())):
        raise ValueError("Expected integer budgets strictly between zero and the denominator")
    for k, n in (("binary_depth", 28), ("binary_leaves", 392), ("binary_edges", 49061)):
        if type(cert[k]) is not int or cert[k] != n:
            raise ValueError("Unexpected " + k)
    files = cert["files"]
    if type(files) is not dict or set(files) != set(INPUTS):
        raise ValueError("Expected four named inputs")
    for k, name in INPUTS.items():
        item = files[k]
        if type(item) is not list or len(item) != 2 or item[0] != name:
            raise ValueError("Unexpected input path for " + k)
    for digest in [cert["naslund_archive_sha256"], *(v[1] for v in files.values())]:
        if type(digest) is not str or not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError("Invalid SHA-256 encoding")


def rat(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def ceil_div(a, b):
    return -((-a) // b)


def unit_log(a, b):
    """Outward integer bounds for SCALE * log(a / b), 1 <= a/b <= 2."""
    lo = (a - b) * SCALE // (a + b)
    hi = ceil_div((a - b) * SCALE, a + b)
    step_lo = lo * lo // SCALE
    step_hi = ceil_div(hi * hi, SCALE)
    acc_lo = 0
    acc_hi = 0
    for j in range(40):
        acc_lo += lo // (2 * j + 1)
        acc_hi += ceil_div(hi, 2 * j + 1)
        lo = lo * step_lo // SCALE
        hi = ceil_div(hi * step_hi, SCALE)
    tail = ceil_div(2 * hi * SCALE, 81 * (SCALE - step_hi))
    return 2 * acc_lo, 2 * acc_hi + tail


LOG2 = unit_log(2, 1)


@cache
def log_bounds(x):
    if x <= 0:
        raise ValueError("log_bounds: nonpositive argument")
    a, b = x.numerator, x.denominator
    k = a.bit_length() - b.bit_length()
    if k < 0:
        a <<= -k
    else:
        b <<= k
    if a < b:
        a *= 2
        k -= 1
    lo, hi = unit_log(a, b)
    if k >= 0:
        return lo + k * LOG2[0], hi + k * LOG2[1]
    return lo + k * LOG2[1], hi + k * LOG2[0]


@cache
def power_lower(x, f):
    """Outward lower bound for SCALE * x^f with 0 < x <= 1, f >= 0."""
    if not (0 < x <= 1 and f >= 0):
        raise ValueError("power_lower: domain error")
    z = ceil_div(-log_bounds(x)[0] * f.numerator, f.denominator)
    if not (0 <= z <= 2 * SCALE):
        raise ValueError("power_lower: z out of range")
    lo = SCALE
    hi = SCALE
    for k in range(45, 0, -1):
        lo, hi = SCALE - ceil_div(z * hi, SCALE * k), SCALE - (z * lo) // (SCALE * k)
    return lo


def find_json(archive, fragment):
    names = [n for n in archive.namelist() if fragment in n and n.endswith(".json")]
    if len(names) != 1:
        raise ValueError(f"Expected 1 JSON matching {fragment}, got {len(names)}")
    return json.loads(archive.read(names[0]).decode("utf-8"))


def open_pinned_archive(source_bytes, expected_archive_sha):
    raw = source_bytes.decode("utf-8")
    blob = re.search(r'PAYLOAD\s*=\s*"""(.*?)"""', raw, re.DOTALL)
    if not blob:
        raise ValueError("PAYLOAD not found in source TeX")
    payload = base64.b64decode("".join(blob.group(1).split()), validate=True)
    if hashlib.sha256(payload).hexdigest() != expected_archive_sha:
        raise ValueError("Embedded Naslund archive SHA-256 mismatch")
    return zipfile.ZipFile(io.BytesIO(payload))


def incoming_bruteforce(points, primes):
    """Reference O(n^2) bitmask incoming precedence graph for cross-checking d=1,2,3."""
    size = len(points)
    masks = [(1 << size) - 1] * size
    for axis, p in enumerate(primes):
        words = [tuple(point[axis]) for point in points]
        prefixes = defaultdict(int)
        for i, word in enumerate(words):
            for j in range(1, len(word) + 1):
                prefixes[word[:j]] |= 1 << i
        residues = {(t * t) % p for t in range(1, p)}
        grouped = {}
        for word in set(words):
            mask = prefixes[word]
            for j, digit in enumerate(word):
                for r in residues:
                    mask |= prefixes.get(word[:j] + ((digit - r) % p,), 0)
            grouped[word] = mask
        for i, word in enumerate(words):
            masks[i] &= grouped[word]
    for i in range(size):
        masks[i] ^= 1 << i
        if masks[i] >> i != 0:
            raise ValueError("Topological order violation in brute-force check")
    return masks


def build_accept5(length):
    """All mod-5 words x of given length that precede y (first differing digit y-x in QR_5, or x==y)."""
    qr5 = {1, 4}
    total = 5 ** length
    digs = []
    for x in range(total):
        v = x
        ds = []
        for _ in range(length):
            ds.append(v % 5)
            v //= 5
        digs.append(ds[::-1])
    acc = []
    for y in range(total):
        dy = digs[y]
        row = []
        for x in range(total):
            dx = digs[x]
            ok = True
            for p, q in zip(dx, dy):
                if p != q:
                    ok = ((q - p) % 5) in qr5
                    break
            if ok:
                row.append(x)
        acc.append(row)
    return acc


def verify_215_kikuchi(archive, k6_bytes):
    """
    Verifies the (5, 43) Depth-6 Kikuchi-Markov schedule (17^6 = 24,137,569 words) in exact
    integer arithmetic:
      1. K_17 matches Naslund's pinned q215-depth3-product.json depth-1 residue set,
      2. Strict topological acyclicity of K_17 and zero same-mod-43 edges (exactness of mod-5 recursion),
      3. Brute-force incoming() equivalence check at d=1 (17), d=2 (289), and d=3 (4,913),
      4. Exact integer recursive mod-5 longest-path sweep over all 17^6 = 24,137,569 words -> exact L_6.
    """
    raw = json.loads(k6_bytes.decode("ascii"))
    if raw["primes"] != [5, 43] or int(raw["depth"]) != 6:
        raise ValueError("Invalid (5,43) Kikuchi metadata")
    k_ord = [(int(a), int(b)) for a, b in raw["kernel_17_topo"]]
    if len(k_ord) != 17 or len(set(k_ord)) != 17:
        raise ValueError("Invalid K_17 kernel cardinality")

    # Verify K_17 matches Naslund's pinned q215 depth-1 projections
    q215_nas = find_json(archive, "/q215-")
    nas_k17 = {(int(pt[0][0]), int(pt[1][0])) for pt in q215_nas["points"]}
    if set(k_ord) != nas_k17:
        raise ValueError("K_17 does not match Naslund pinned q215 kernel")

    qr5 = {(t * t) % 5 for t in range(1, 5)}
    qr43 = {(t * t) % 43 for t in range(1, 43)}

    full_preds = [[] for _ in range(17)]
    same5_preds = [[] for _ in range(17)]
    for i in range(17):
        for j in range(17):
            if i == j:
                continue
            d5 = (k_ord[j][0] - k_ord[i][0]) % 5
            d43 = (k_ord[j][1] - k_ord[i][1]) % 43
            if (d5 == 0 or d5 in qr5) and (d43 == 0 or d43 in qr43):
                if not (i < j):
                    raise ValueError("K_17 topological order violation")
                if d43 == 0:
                    raise ValueError("Unexpected same-mod-43 edge in K_17")
                if d5 == 0:
                    same5_preds[j].append(i)
                else:
                    full_preds[j].append(i)

    has_same5_out = [False] * 17
    for j in range(17):
        for i in same5_preds[j]:
            has_same5_out[i] = True
    ad5 = [k_ord[i][0] for i in range(17)]

    W3 = raw["W3_int"]
    R = raw["R_int"]
    if len(W3) != 17 or len(R) != 17:
        raise ValueError("Invalid W3/R outer shape")
    for a in range(17):
        if len(W3[a]) != 17 or len(R[a]) != 17:
            raise ValueError("Invalid W3/R middle shape")
        for b in range(17):
            if len(W3[a][b]) != 17 or len(R[a][b]) != 17:
                raise ValueError("Invalid W3/R inner shape")
            for c in range(17):
                if not (isinstance(W3[a][b][c], int) and W3[a][b][c] > 0):
                    raise ValueError("Nonpositive W3 weight")
                if not (isinstance(R[a][b][c], int) and R[a][b][c] > 0):
                    raise ValueError("Nonpositive R weight")

    acc5 = {L: build_accept5(L) for L in range(6)}

    def sweep_exact(floor_w5, prefix, d, total_d, weight_fn):
        if d == 1:
            full_end = [0] * 17
            raw5 = [0] * 5
            for a in range(17):
                d5 = ad5[a]
                fl = floor_w5[d5]
                for b in full_preds[a]:
                    if full_end[b] > fl:
                        fl = full_end[b]
                for b in same5_preds[a]:
                    if full_end[b] > fl:
                        fl = full_end[b]
                end = fl + weight_fn(prefix, a)
                full_end[a] = end
                if end > raw5[d5]:
                    raw5[d5] = end
            return max(full_end), raw5
        M_sub = 5 ** (d - 1)
        M_cur = 5 * M_sub
        full_end = [0] * 17
        summary5 = [None] * 17
        raw5_out = [0] * M_cur
        acc_sub = acc5[d - 1]
        for a in range(17):
            ext_full = 0
            for b in full_preds[a]:
                if full_end[b] > ext_full:
                    ext_full = full_end[b]
            d5 = ad5[a]
            base = d5 * M_sub
            inner_fl = [v if v > ext_full else ext_full for v in floor_w5[base : base + M_sub]]
            for b in same5_preds[a]:
                sb = summary5[b]
                for j in range(M_sub):
                    if sb[j] > inner_fl[j]:
                        inner_fl[j] = sb[j]
            fa, raw_a = sweep_exact(inner_fl, prefix + (a,), d - 1, total_d, weight_fn)
            full_end[a] = fa
            for j in range(M_sub):
                if raw_a[j] > raw5_out[base + j]:
                    raw5_out[base + j] = raw_a[j]
            if has_same5_out[a]:
                summary5[a] = [max(raw_a[x] for x in acc_sub[y]) for y in range(M_sub)]
        return max(full_end), raw5_out

    # Self-audit: exact integer equivalence between sweep_exact and brute-force incoming() at d=1,2,3!
    # d=1
    w1_test = [W3[a][0][0] for a in range(17)]
    L1_rec, _ = sweep_exact([0] * 5, (), 1, 1, lambda _p, a: w1_test[a])
    inc1 = incoming_bruteforce([[[k_ord[a][0]], [k_ord[a][1]]] for a in range(17)], [5, 43])
    bf1 = [0] * 17
    for v in range(17):
        m = inc1[v]
        mx = 0
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            if bf1[u] + w1_test[u] > mx:
                mx = bf1[u] + w1_test[u]
        bf1[v] = mx
    if L1_rec != max(bf1[i] + w1_test[i] for i in range(17)):
        raise ValueError("Recursive sweep mismatch at d=1")

    # d=2
    L2_rec, _ = sweep_exact([0] * 25, (), 2, 2, lambda p, a: W3[p[0]][a][0])
    pts2 = [[[k_ord[a][0], k_ord[b][0]], [k_ord[a][1], k_ord[b][1]]] for a in range(17) for b in range(17)]
    w2_test = [W3[a][b][0] for a in range(17) for b in range(17)]
    inc2 = incoming_bruteforce(pts2, [5, 43])
    bf2 = [0] * 289
    for v in range(289):
        m = inc2[v]
        mx = 0
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            if bf2[u] + w2_test[u] > mx:
                mx = bf2[u] + w2_test[u]
        bf2[v] = mx
    if L2_rec != max(bf2[i] + w2_test[i] for i in range(289)):
        raise ValueError("Recursive sweep mismatch at d=2")

    # d=3
    L3_rec, _ = sweep_exact([0] * 125, (), 3, 3, lambda p, a: W3[p[0]][p[1]][a])
    pts3 = [
        [[k_ord[a][0], k_ord[b][0], k_ord[c][0]], [k_ord[a][1], k_ord[b][1], k_ord[c][1]]]
        for a in range(17) for b in range(17) for c in range(17)
    ]
    w3_test = [W3[a][b][c] for a in range(17) for b in range(17) for c in range(17)]
    inc3 = incoming_bruteforce(pts3, [5, 43])
    bf3 = [0] * 4913
    for v in range(4913):
        m = inc3[v]
        mx = 0
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            if bf3[u] + w3_test[u] > mx:
                mx = bf3[u] + w3_test[u]
        bf3[v] = mx
    if L3_rec != max(bf3[i] + w3_test[i] for i in range(4913)):
        raise ValueError("Recursive sweep mismatch at d=3")

    # Exact depth-6 longest-path sweep over all 17^6 = 24,137,569 words!
    def w6_fn(p, a):
        return W3[p[0]][p[1]][p[2]] * R[p[1]][p[2]][p[3]] * R[p[2]][p[3]][p[4]] * R[p[3]][p[4]][a]

    L6_exact, _ = sweep_exact([0] * (5 ** 6), (), 6, 6, w6_fn)
    if L6_exact <= 0:
        raise ValueError("Nonpositive L6_exact")

    return W3, R, L6_exact


def moment_215_d6_lower(W3, R, L6_exact, f_215):
    """
    Exact outward-rounded 2^160 lower bound for:
      sum_{a0..a5 in 0..16} (W3[a0,a1,a2] * R[a1,a2,a3] * R[a2,a3,a4] * R[a3,a4,a5] / L6_exact)^f_215.

    Choose M_R = max(R) and M_W = L6_exact / M_R^3.
    Every factor W3[a,b,c] / M_W and R[b,c,d] / M_R lies strictly in (0, 1], and their product
    equals w_6 / L6_exact identically. Thus exact integer matrix multiplication over outward-rounded
    power_lower() factors yields a rigorous lower bound on the 24,137,569-term moment sum!
    """
    M_R = max(R[a][b][c] for a in range(17) for b in range(17) for c in range(17))
    M_W = Fraction(L6_exact, M_R ** 3)
    # Verify every single factor is strictly in (0, 1]
    pW = [[[0] * 17 for _ in range(17)] for _ in range(17)]
    pR = [[[0] * 17 for _ in range(17)] for _ in range(17)]
    for a in range(17):
        for b in range(17):
            for c in range(17):
                xW = Fraction(W3[a][b][c], 1) / M_W
                xR = Fraction(R[a][b][c], M_R)
                if not (0 < xW <= 1 and 0 < xR <= 1):
                    raise ValueError("Kikuchi factor outside (0, 1]")
                pW[a][b][c] = power_lower(xW, f_215)
                pR[a][b][c] = power_lower(xR, f_215)

    # Exact integer transfer-matrix contraction (4 factors -> divide by SCALE^4 at end!)
    # v[b][c] = sum_a pW[a][b][c] (scale: SCALE^1)
    v = [[sum(pW[a][b][c] for a in range(17)) for c in range(17)] for b in range(17)]
    for _ in range(3):
        # nxt[c][d] = sum_b v[b][c] * pR[b][c][d]
        nxt = [[0] * 17 for _ in range(17)]
        for c in range(17):
            for d in range(17):
                nxt[c][d] = sum(v[b][c] * pR[b][c][d] for b in range(17))
        v = nxt
    total_num = sum(v[c][d] for c in range(17) for d in range(17))
    return Fraction(total_num, SCALE ** 4)


def parse_chords_437(chords_gz_bytes):
    text = gzip.decompress(chords_gz_bytes).decode("ascii")
    lines = text.splitlines()
    span = int(lines[0])
    weights = {}
    total_count = 0
    for row in lines[1:]:
        if not row.strip():
            continue
        low, high, count, high_weight = [int(x) for x in row.split()]
        if not (0 < low <= high <= span and count > 0):
            raise ValueError("Invalid chord row bounds")
        if not (0 <= high_weight <= count * (high - low)):
            raise ValueError("Invalid chord high_weight")
        a = Fraction(low, span)
        b = Fraction(high, span)
        right = Fraction(high_weight, high - low) if high > low else Fraction(0)
        left_w = count - right
        if left_w:
            weights[a] = weights.get(a, Fraction(0)) + left_w
        if right:
            weights[b] = weights.get(b, Fraction(0)) + right
        total_count += count
    if total_count != 3645 * 3645:
        raise ValueError(f"Expected 3645^2 chord vertices, got {total_count}")
    return list(weights.items())


def chord_lower(chord_weights, power):
    if not (0 <= power <= 1):
        raise ValueError("chord_lower: power out of [0, 1]")
    acc = 0
    for point, weight in chord_weights:
        prod = weight * power_lower(point, power)
        acc += prod.numerator // prod.denominator
    return Fraction(acc, SCALE)


def verify_binary_dictionary(archive, bin_bytes, depth, expected_leaves, expected_edges):
    states = find_json(archive, "/binary-cert-")["states"]

    def windows(s):
        a, b, c, d, q = s["windows"]
        return [None if l < 0 else (Fraction(l, q), Fraction(r, q)) for l, r in ((a, b), (c, d))]

    def original_words(d_lim):
        stops = []
        remaining = []

        def walk(j, k, u, v):
            present = [p for p, w in enumerate(windows(states[j])) if w is not None]
            if len(present) == 1:
                if {br["r"] for br in states[j]["branches"]} != {present[0], present[0] + 2}:
                    raise ValueError("Binary state branch parity mismatch")
                if not all(br["child"] == 1 for br in states[j]["branches"]):
                    raise ValueError("Binary stop branch child != 1")
                stops.append((k, (u + v * present[0]) % (2 * (4 ** k))))
            elif k == d_lim:
                remaining.append(j)
            else:
                for br in states[j]["branches"]:
                    walk(br["child"], k + 1, u + v * (br["r"] + 4 * br["swap"]), v * 4 * (1 - 2 * int(br["reflect"])))

        walk(1, 0, 0, 1)
        return set(stops), Counter(remaining)

    raw = json.loads(bin_bytes.decode("utf-8"))
    leaves = sorted((int(k), int(r), Fraction(int(s), int(t)), Fraction(int(n), int(d))) for k, r, s, t, n, d in raw)
    actual = {(k, r) for k, r, _, _ in leaves}
    known, remaining = original_words(depth)
    known1, remaining1 = original_words(depth + 1)
    if not (len(actual) == len(leaves) == expected_leaves and actual == known and remaining == remaining1 and len(known1) > len(known)):
        raise ValueError("Binary dictionary completeness failed")

    leaves.sort(key=lambda h: h[2] + h[3])
    edge_count = 0
    for i, (k, r, t, w) in enumerate(leaves):
        if not (1 <= k <= depth and 0 <= r < 2 * (4 ** k) and 0 <= t < t + w <= 1):
            raise ValueError("Invalid binary leaf interval")
        for j, (l, s, u, _v) in enumerate(leaves):
            if i == j:
                continue
            m = min(k, l)
            mod = 2 * (4 ** m)
            delta = (s - r) % mod
            if delta % (4 ** m) == 0:
                raise ValueError("Binary leaf residue collision")
            val = (delta & -delta).bit_length() - 1
            if val % 2 == 0 and (delta >> val) % 8 == 1:
                if not (t + w <= u and i < j):
                    raise ValueError(f"Binary 2-adic precedence failed for ({i}, {j})")
                edge_count += 1
    if edge_count != expected_edges:
        raise ValueError(f"Expected {expected_edges} binary edges, got {edge_count}")
    return leaves, edge_count


def audit_zero_float_ast(filepath):
    """AST self-audit: confirms zero float constants, zero float() calls, zero math/numpy imports."""
    src = open(filepath, "r", encoding="utf-8").read()
    tree = ast.parse(src)
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"float literal at line {node.lineno}")
        elif isinstance(node, ast.Name) and node.id == "float":
            # Allow only inside the docstring or audit function itself? No, check ast.Call!
            pass
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            violations.append(f"float() call at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("math", "cmath", "numpy", "scipy"):
                    violations.append(f"forbidden import {alias.name} at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom) and node.module in ("math", "cmath", "numpy", "scipy"):
            violations.append(f"forbidden from-import {node.module} at line {node.lineno}")
    if violations:
        raise ValueError(f"AST zero-float audit failed: {violations}")
    return 0


def verify_all(cert, files_data, precomp=None):
    validate_certificate(cert)
    for key, (_fname, expected_sha) in cert["files"].items():
        if hashlib.sha256(files_data[key]).hexdigest() != expected_sha:
            raise ValueError(f"SHA-256 mismatch for {key}")

    alpha = rat(cert["alpha"])
    den = cert["budget_den"]
    budgets = {k: Fraction(v, den) for k, v in cert["budgets_num"].items()}

    if precomp is None:
        with open_pinned_archive(files_data["source"], cert["naslund_archive_sha256"]) as arc:
            chains = find_json(arc, "capacity-bound/bound")["prime_chains"]
            if tuple(p for p, _ in chains) != PRIMES:
                raise ValueError("Unexpected prime chain list")
            for p, chain in chains:
                residues = {(x * x) % p for x in range(1, p)}
                for idx, x in enumerate(chain):
                    for y in chain[idx + 1:]:
                        if (y - x) % p not in residues:
                            raise ValueError(f"Paley chain {p} invalid forward difference")
            k215 = verify_215_kikuchi(arc, files_data["kikuchi_215"])
            leaves_bin, bin_edges = verify_binary_dictionary(
                arc,
                files_data["binary_cert"],
                int(cert["binary_depth"]),
                int(cert["binary_leaves"]),
                int(cert["binary_edges"]),
            )
        chord_weights = parse_chords_437(files_data["chords_437_gz"])
    else:
        chains, k215, chord_weights, leaves_bin, bin_edges = precomp

    c = 2 * alpha - 1

    # 1. Six Paley prime chains
    for p, chain in chains:
        f_p = budgets[str(p)]
        lhs = log_bounds(Fraction(len(chain), 1))[0]
        target = c * log_bounds(Fraction(p, 1))[1]
        if not ((1 - f_p) * lhs > target):
            raise ValueError(f"Paley chain {p} budget failed")

    # 2. (5, 43) depth-6 Kikuchi-Markov schedule (17^6 = 24,137,569 words)
    f_215 = budgets["5,43"]
    W3, R, L6_exact = k215
    mom_215 = moment_215_d6_lower(W3, R, L6_exact, f_215)
    if not (log_bounds(mom_215)[0] > c * log_bounds(Fraction(215 ** 6, 1))[1]):
        raise ValueError("(5,43) depth-6 moment budget failed")

    # 3. (19, 23) doubled chord schedule (13,286,025 words)
    f_437 = budgets["19,23"]
    mom_437 = chord_lower(chord_weights, f_437)
    base_437 = (19 ** 3 * 23 ** 2) ** 2
    if not (log_bounds(mom_437)[0] > c * log_bounds(Fraction(base_437, 1))[1]):
        raise ValueError("(19,23) moment budget failed")

    # 4. Depth-28 Binary first-return dictionary (392 leaves)
    f_bin = budgets["binary"]
    base_4 = Fraction(power_lower(Fraction(1, 4), alpha), SCALE)
    val_bin = sum(
        2 * (base_4 ** (k + 1)) * (Fraction(power_lower(w, f_bin * Fraction(1, 32)), SCALE) ** 32)
        for k, _, _, w in leaves_bin
    )
    if not (val_bin > 1):
        raise ValueError(f"Binary return moment {val_bin} <= 1")

    # 5. Strict budget sum > alpha
    surplus = sum(budgets.values()) - alpha
    if not (surplus > 0):
        raise ValueError(f"Budget sum <= alpha: surplus={surplus}")

    return {
        "alpha": alpha,
        "surplus": surplus,
        "L6_exact": L6_exact,
        "bin_edges": bin_edges,
        "precomp": (chains, k215, chord_weights, leaves_bin, bin_edges),
    }


def run_negative_controls(cert, files_data, precomp):
    controls = []

    c1 = copy.deepcopy(cert)
    c1["alpha"] = [cert["alpha"][0] + 10, cert["alpha"][1]]
    c1["alpha_decimal"] = "0." + str(c1["alpha"][0])
    controls.append(("NC1_alpha_inflated", c1))

    c2 = copy.deepcopy(cert)
    c2["budgets_num"]["3"] += 1000
    controls.append(("NC2_paley3_budget_fail", c2))

    c3 = copy.deepcopy(cert)
    c3["budgets_num"]["5,43"] += 10000
    controls.append(("NC3_5_43_d6_budget_fail", c3))

    c4 = copy.deepcopy(cert)
    c4["budgets_num"]["19,23"] += 10000
    controls.append(("NC4_19_23_budget_fail", c4))

    c5 = copy.deepcopy(cert)
    c5["budgets_num"]["binary"] += 1000
    controls.append(("NC5_binary_d28_budget_fail", c5))

    c6 = copy.deepcopy(cert)
    c6["files"]["kikuchi_215"][1] = "0" * 64
    controls.append(("NC6_bad_kikuchi_sha", c6))

    c7 = copy.deepcopy(cert)
    c7["files"]["binary_cert"][1] = "0" * 64
    controls.append(("NC7_bad_binary_sha", c7))

    extra = copy.deepcopy(cert)
    extra["budgets_num"]["3"] -= 1000000
    extra["budgets_num"]["unchecked"] = 1000000
    controls.append(("NC8_unchecked_component", extra))
    decimal = copy.deepcopy(cert)
    decimal["alpha_decimal"] = "0.99"
    controls.append(("NC9_wrong_decimal", decimal))
    boolean = copy.deepcopy(cert)
    boolean["budgets_num"]["3"] = True
    controls.append(("NC10_boolean_weight", boolean))
    file = copy.deepcopy(cert)
    file["files"]["source"][0] = "unlisted.tex"
    controls.append(("NC11_wrong_path", file))

    expected = [
        "Paley chain 3 budget failed", "Paley chain 3 budget failed",
        "(5,43) depth-6 moment budget failed", "(19,23) moment budget failed",
        "Binary return moment ", "SHA-256 mismatch for kikuchi_215",
        "SHA-256 mismatch for binary_cert", "Expected exactly nine named budgets",
        "Exponent decimal differs from rational", "Expected integer budgets",
        "Unexpected input path for source",
    ]
    rejected = 0
    for (name, bad), reason in zip(controls, expected, strict=True):
        try:
            verify_all(bad, files_data, precomp=precomp)
        except ValueError as err:
            if not str(err).startswith(reason):
                raise AssertionError(f"{name} failed for the wrong reason") from err
            rejected += 1
        else:
            raise AssertionError(f"Negative control {name} was NOT rejected!")
    malformed = [(b'{"a":1,"a":2}', "Duplicate JSON key"),
                 (b'{"a":1.5}', "Non-integer JSON number"),
                 (b'{"a":NaN}', "Non-integer JSON number")]
    for raw, reason in malformed:
        try:
            load_certificate(raw)
        except ValueError as err:
            if not str(err).startswith(reason):
                raise AssertionError("Malformed JSON failed for the wrong reason") from err
            rejected += 1
        else:
            raise AssertionError("Malformed certificate accepted")
    return rejected, len(controls) + len(malformed)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ast_viol = audit_zero_float_ast(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c4b_cert.json")
    with open(cert_path, "rb") as f:
        cert_raw = f.read()
    cert_sha = hashlib.sha256(cert_raw).hexdigest()
    cert = load_certificate(cert_raw)

    files_data = {}
    for key, (fname, _sha) in cert["files"].items():
        with open(os.path.join(here, fname), "rb") as f:
            files_data[key] = f.read()

    res = verify_all(cert, files_data)
    rej, tot = run_negative_controls(cert, files_data, res["precomp"])

    print("C_4b FINITE CHECKS PASSED (AST-zero-float exact int/Fraction)")
    print(f"  AST float violations : {ast_viol}")
    print(f"  cert SHA-256         : {cert_sha}")
    print(f"  candidate exponent   : alpha = {res['alpha']} = {cert['alpha_decimal']}")
    print(f"  (5,43) d=6 exact L6  : {res['L6_exact']} (17^6 = 24,137,569 words)")
    print(f"  binary d=28 edges    : {res['bin_edges']} ({cert['binary_leaves']} leaves)")
    print(f"  exact surplus        : {res['surplus']} > 0")
    print(f"  negative controls    : {rej}/{tot} REJECTED")


if __name__ == "__main__":
    main()
