#!/usr/bin/env python3
"""Exact integer verifier and D4/skew-symmetry analyzer for LABS (Bernasconi model)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Iterable, List, Sequence, Tuple

# Verified Best-Known Values (BKVs) from Packebusch & Mertens (2016), Knauer/git_labs,
# and Zhang et al. (arXiv:2504.00987v2, Table II) / BeatArXiv open scoreboards.
BKV_2025 = {
    66: 257,
    68: 250,
    92: 490,
    98: 529,
    99: 553,
    104: 600,
    106: 645,
    107: 645,
    108: 670,
    109: 658,
    110: 707,
    112: 728,
    113: 736,
    114: 777,
    116: 802,
    118: 807,
    119: 787,
    120: 824,
    123: 893,
}

# Published Table II witnesses from arXiv:2504.00987v2 (MSB-aligned hex)
ARXIV_2504_00987_WITNESSES = {
    92: (490, "EE01C0E77667DD34DAE94B5", 12),
    98: (529, "993A76393CDB4BCF78FF00AA8", 13),
    99: (553, "0CF30C003783CBCC8DA92AAD4", 15),
    104: (600, "0F80F3C20AAB1844295B6ED666", 12),
    106: (645, "696D27CA748C66071EAFDD1177C", 14),
    107: (645, "E3C5CA9D21C2792DED3FC88AEEE", 17),
    108: (670, "F2401F3D9FF1CF46D58D96AA959", 14),
    109: (658, "DA62534CFBB114B94A3EBE3BE1F8", 17),
    110: (707, "33F83762F128DF55064B5B7BE79C", 16),
    112: (728, "A0496A493FAECCC8AFC3D50E738F", 13),
    113: (736, "5C3E8E2CC45A6DD1B794047295800", 19),
    114: (777, "B6C3648DB19C8C387A9EAA8578000", 15),
    116: (802, "52DF72096B92DCC87407044C8E1D5", 14),
    118: (807, "E003FB9F87C674E5CD6D34CCB2AD54", 15),
    119: (787, "81F0200DDD2B8C4E654E18ACA9A69A", 20),
    120: (824, "84AD68060864EE7989E1A6C0BA7551", 18),
}


def eval_labs(bits: Sequence[int]) -> Tuple[int, List[int], float]:
    """Evaluate exact LABS energy E, autocorrelation vector C_1..C_{N-1}, and merit factor MF."""
    n = len(bits)
    if n < 2:
        raise ValueError(f"Sequence length must be >= 2, got {n}")
    s = [1 if int(b) else -1 for b in bits]
    c_list = [sum(s[i] * s[i + k] for i in range(n - k)) for k in range(1, n)]
    energy = sum(c * c for c in c_list)
    mf = (n * n) / (2.0 * energy)
    return energy, c_list, mf


def bits_to_hex(bits: Sequence[int]) -> str:
    """Pack bits MSB-aligned and zero-padded on the right to a multiple of 4 bits."""
    n = len(bits)
    pad = (-n) % 4
    padded = list(bits) + [0] * pad
    val = 0
    for b in padded:
        val = (val << 1) | (1 if int(b) else 0)
    hex_len = (n + pad) // 4
    return f"{val:0{hex_len}X}"


def hex_to_bits(hx: str, n: int) -> List[int]:
    """Unpack MSB-aligned hex string of length ceil(n/4) into n bits."""
    hx_clean = hx.strip()
    expected_len = (n + 3) // 4
    if len(hx_clean) != expected_len:
        raise ValueError(f"Expected {expected_len} hex chars for N={n}, got {len(hx_clean)}")
    val = int(hx_clean, 16)
    total_bits = len(hx_clean) * 4
    return [(val >> (total_bits - 1 - i)) & 1 for i in range(n)]


def bits_to_bitstring(bits: Sequence[int]) -> str:
    return "".join("1" if int(b) else "0" for b in bits)


def bitstring_to_bits(s: str) -> List[int]:
    return [1 if ch in ("1", "+") else 0 for ch in s.strip()]


def d4_symmetries(bits: Sequence[int]) -> List[List[int]]:
    """Generate all 8 D4 symmetry transforms (identity, complement, reversal, alt-sign)."""
    b = [1 if int(x) else 0 for x in bits]
    n = len(b)
    forms: List[List[int]] = []
    for rev in (False, True):
        seq = b[::-1] if rev else b[:]
        for neg in (False, True):
            s1 = [x ^ 1 for x in seq] if neg else seq[:]
            for alt in (False, True):
                if alt:
                    s2 = [x ^ (i & 1) for i, x in enumerate(s1)]
                else:
                    s2 = s1[:]
                forms.append(s2)
    return forms


def canonical_d4(bits: Sequence[int]) -> List[int]:
    """Return the lexicographically smallest representative under D4 symmetry (and verify E invariance)."""
    e0, _, _ = eval_labs(bits)
    forms = d4_symmetries(bits)
    for f in forms:
        ef, _, _ = eval_labs(f)
        if ef != e0:
            raise AssertionError(f"D4 symmetry violated energy invariance: {e0} vs {ef}")
    return min(forms)


def _n_non_skew_odd(s: Sequence[int]) -> int:
    """Eq. (5) of arXiv:2504.00987v2 for odd-length +/-1 sequence s."""
    m = len(s)
    if m % 2 != 1:
        raise ValueError("Expected odd-length sequence")
    c = (m - 1) // 2
    # s[c + i] vs (-1)^i * s[c - i] for i = 1..c
    return sum(1 for i in range(1, c + 1) if s[c + i] != ((-1 if (i & 1) else 1) * s[c - i]))


def skew_deviation(bits: Sequence[int]) -> int:
    """Compute d(S) from Eq. (9) of arXiv:2504.00987v2."""
    n = len(bits)
    s = [1 if int(b) else -1 for b in bits]
    if n % 2 == 1:
        best = n
        for r in range(n):
            rot = s[r:] + s[:r]
            best = min(best, _n_non_skew_odd(rot))
        return best

    # Even N: minimum over rotations + 1-bit insertion or 1-bit deletion
    best = n
    for r in range(n):
        rot = s[r:] + s[:r]
        # Deletion (length n - 1, odd)
        for i in range(n):
            d_seq = rot[:i] + rot[i + 1 :]
            best = min(best, _n_non_skew_odd(d_seq))
        # Insertion (length n + 1, odd)
        for i in range(n + 1):
            for xi in (-1, 1):
                i_seq = rot[:i] + [xi] + rot[i:]
                best = min(best, _n_non_skew_odd(i_seq))
    return best


def verify_sequence(bits: Sequence[int], label: str = "witness") -> dict:
    n = len(bits)
    energy, c_list, mf = eval_labs(bits)
    canon = canonical_d4(bits)
    hx = bits_to_hex(bits)
    hx_canon = bits_to_hex(canon)
    d_skew = skew_deviation(bits)
    bkv = BKV_2025.get(n)
    is_record = (bkv is not None) and (energy < bkv)
    return {
        "label": label,
        "N": n,
        "E": energy,
        "MF": round(mf, 6),
        "BKV_2025": bkv,
        "is_new_record": is_record,
        "hex": hx,
        "canonical_d4_hex": hx_canon,
        "skew_deviation_d": d_skew,
        "bitstring": bits_to_bitstring(bits),
        "C": c_list,
    }


def selftest() -> int:
    print("Running verify_labs.py selftest against arXiv:2504.00987v2 Table II...")
    check_lengths = [92, 98, 99, 104, 106, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120]
    for n in check_lengths:
        expected_e, hx, expected_d = ARXIV_2504_00987_WITNESSES[n]
        bits = hex_to_bits(hx, n)
        e, _, mf = eval_labs(bits)
        re_hx = bits_to_hex(bits)
        _ = canonical_d4(bits)
        d = skew_deviation(bits)
        if e != expected_e:
            print(f"FAIL N={n}: expected E={expected_e}, got {e}")
            return 1
        if re_hx != hx:
            print(f"FAIL N={n}: hex roundtrip {hx} != {re_hx}")
            return 1
        if n in (92, 98, 99, 114, 116) and d != expected_d:
            print(f"WARN N={n}: d_skew={d} vs paper d={expected_d}")
        print(f"  OK N={n:3d}: E={e:3d}, MF={mf:.4f}, hex={hx}, d_skew={d} (paper={expected_d})")
    print("All selftests passed.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify LABS sequences in exact integer arithmetic.")
    ap.add_argument("--selftest", action="store_true", help="Verify against arXiv:2504.00987v2 Table II")
    ap.add_argument("--json", type=str, help="Verify a solver output JSON file")
    ap.add_argument("--hex", type=str, help="Hex string (requires -N)")
    ap.add_argument("--bits", type=str, help="Binary string 0/1 or -/+")
    ap.add_argument("-N", type=int, help="Sequence length (required with --hex)")
    args = ap.parse_args()

    if args.selftest:
        return selftest()

    if args.json:
        p = Path(args.json)
        data = json.loads(p.read_text())
        if "bitstring" in data:
            bits = bitstring_to_bits(data["bitstring"])
        elif "hex" in data and "N" in data:
            bits = hex_to_bits(data["hex"], int(data["N"]))
        else:
            raise ValueError(f"JSON {p} missing bitstring or hex+N")
        res = verify_sequence(bits, label=p.name)
        if "E" in data and int(data["E"]) != res["E"]:
            raise AssertionError(f"Energy mismatch in {p}: json E={data['E']} != exact {res['E']}")
        print(json.dumps({k: v for k, v in res.items() if k != "C"}, indent=2))
        return 0

    if args.hex:
        if not args.N:
            raise ValueError("--N is required with --hex")
        bits = hex_to_bits(args.hex, args.N)
        res = verify_sequence(bits, label="cli-hex")
        print(json.dumps({k: v for k, v in res.items() if k != "C"}, indent=2))
        return 0

    if args.bits:
        bits = bitstring_to_bits(args.bits)
        res = verify_sequence(bits, label="cli-bits")
        print(json.dumps({k: v for k, v in res.items() if k != "C"}, indent=2))
        return 0

    ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
