#!/usr/bin/env python3
"""Physical cross-length seed generator and D4 deduplicator for LABS."""

from __future__ import annotations

import argparse
import json
import re
import urllib.request
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from verify_labs import (
    ARXIV_2504_00987_WITNESSES,
    bitstring_to_bits,
    bits_to_bitstring,
    d4_symmetries,
    eval_labs,
    hex_to_bits,
)

ROOT = Path(__file__).resolve().parent
DATA_DIR = ROOT / "data"
SEEDS_DIR = ROOT / "seeds"
RECORDS_DIR = ROOT / "records"

SKEW_2018_URL = "https://raw.githubusercontent.com/borkob/git_labs/master/results-2018/2018-labs-skew.txt"
KNAUER_2004_URL = "https://raw.githubusercontent.com/borkob/git_labs/master/results-2016/2004-Knauer-original.txt"

# Additional verified second sequence for N=92 from arXiv:2504.00987v2 Table II
EXTRA_ARXIV_WITNESSES = [
    (92, 490, "BB5495B2233288618FBC1E0"),
]


def _ensure_cached(url: str, local_path: Path) -> str:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    if local_path.exists():
        return local_path.read_text(errors="ignore")
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "labs-gpu-research/1.0"})
        with urllib.request.urlopen(req, timeout=15) as resp:
            txt = resp.read().decode("utf-8", errors="ignore")
        local_path.write_text(txt)
        return txt
    except Exception as exc:
        print(f"Warning: could not fetch {url}: {exc}")
        return ""


def _fast_d4_key(bits: List[int]) -> bytes:
    """Fast canonical D4 byte key without redundant energy evaluations."""
    forms = d4_symmetries(bits)
    return min(bytes(f) for f in forms)


def _decode_run_length(runs: List[int]) -> List[int]:
    bits: List[int] = []
    cur = 1
    for r in runs:
        bits.extend([cur] * r)
        cur ^= 1
    return bits


def load_all_known_sequences() -> Dict[int, List[Tuple[int, List[int], str]]]:
    """Load verified sequences indexed by length N: [(E, bits, source), ...]."""
    db: Dict[int, List[Tuple[int, List[int], str]]] = {}

    def add_seq(n: int, bits: List[int], expected_e: Optional[int], src: str) -> None:
        if len(bits) != n:
            return
        e, _, _ = eval_labs(bits)
        if expected_e is not None and e != expected_e:
            return
        db.setdefault(n, []).append((e, bits, src))

    # 1. arXiv:2504.00987v2 Table II witnesses
    for n, (e, hx, _) in ARXIV_2504_00987_WITNESSES.items():
        add_seq(n, hex_to_bits(hx, n), e, "arxiv2504")
    for n, e, hx in EXTRA_ARXIV_WITNESSES:
        add_seq(n, hex_to_bits(hx, n), e, "arxiv2504_alt")

    # 2. 2018-labs-skew.txt (borkob/git_labs)
    skew_txt = _ensure_cached(SKEW_2018_URL, DATA_DIR / "2018-labs-skew.txt")
    for line in skew_txt.splitlines():
        parts = line.strip().split()
        if len(parts) >= 4 and parts[0].isdigit() and set(parts[3]) <= {"0", "1"}:
            n = int(parts[0])
            exp_e = int(parts[2]) if parts[2].isdigit() else None
            add_seq(n, bitstring_to_bits(parts[3]), exp_e, "skew2018")

    # 3. 2004-Knauer-original.txt (run-length encoded, space-separated)
    knauer_txt = _ensure_cached(KNAUER_2004_URL, DATA_DIR / "2004-Knauer-original.txt")
    for line in knauer_txt.splitlines():
        m = re.match(r"^\s*(\d+)\*?\s+(\d+)\s+[\d.]+\s+([0-9 ]+)\s*,", line)
        if not m:
            continue
        n = int(m.group(1))
        exp_e = int(m.group(2))
        runs = [int(x) for x in m.group(3).split() if x.isdigit()]
        if sum(runs) == n:
            bits = _decode_run_length(runs)
            add_seq(n, bits, exp_e, "knauer2004")

    # 4. Any local verified records / hunt outputs in records/
    if RECORDS_DIR.exists():
        for p in sorted(RECORDS_DIR.glob("*.json")):
            if p.name.endswith("summary.json"):
                continue
            try:
                data = json.loads(p.read_text())
                if "N" in data and "bitstring" in data:
                    n = int(data["N"])
                    exp_e = int(data["E"]) if "E" in data else None
                    add_seq(n, bitstring_to_bits(data["bitstring"]), exp_e, f"rec:{p.stem}")
            except Exception:
                continue

    # Keep top few unique sequences per N
    cleaned: Dict[int, List[Tuple[int, List[int], str]]] = {}
    for n, items in db.items():
        items.sort(key=lambda x: x[0])
        seen = set()
        uniq = []
        for e, b, src in items:
            k = _fast_d4_key(b)
            if k not in seen:
                seen.add(k)
                uniq.append((e, b, src))
        cleaned[n] = uniq[:12]
    return cleaned


def _nearest_prime(n: int) -> int:
    def is_prime(x: int) -> bool:
        if x < 2:
            return False
        for d in range(2, int(x**0.5) + 1):
            if x % d == 0:
                return False
        return True

    best_p = 2
    best_diff = 10**9
    for cand in range(max(3, n - 30), n + 31):
        if is_prime(cand) and abs(cand - n) < best_diff:
            best_diff = abs(cand - n)
            best_p = cand
    return best_p


def _legendre_bits(p: int) -> List[int]:
    # Legendre symbol (i | p) for i = 0..p-1 with 0 -> 1
    out = []
    for i in range(p):
        if i == 0:
            out.append(1)
        else:
            val = pow(i, (p - 1) // 2, p)
            out.append(1 if val == 1 else 0)
    return out


def generate_candidates(target_n: int, db: Dict[int, List[Tuple[int, List[int], str]]]) -> List[Tuple[int, List[int], str]]:
    """Generate and score cross-length transfer + Legendre candidates for target_n."""
    cands: Dict[bytes, Tuple[int, List[int], str]] = {}

    def consider(bits: List[int], src: str) -> None:
        if len(bits) != target_n:
            return
        k = _fast_d4_key(bits)
        if k not in cands:
            e, _, _ = eval_labs(bits)
            cands[k] = (e, bits, src)

    # 1. Existing sequences of exact length target_n
    for _, b, src in db.get(target_n, []):
        consider(b, f"self({src})")

    # 2. Del(1 bit) from target_n + 1: all rotations (endpoint trim) + interior cuts for top 3
    for idx_s, (_, b, src) in enumerate(db.get(target_n + 1, [])[:6]):
        m = len(b)
        for r in range(m):
            rot = b[r:] + b[:r]
            consider(rot[1:], f"Del0({src},r={r})")
            consider(rot[:-1], f"DelEnd({src},r={r})")
        if idx_s < 2:
            for pos in range(1, m - 1):
                consider(b[:pos] + b[pos + 1 :], f"DelPos({src},p={pos})")

    # 3. Ins(1 bit) into target_n - 1: all rotations + endpoint insertion, plus interior for top 2
    for idx_s, (_, b, src) in enumerate(db.get(target_n - 1, [])[:6]):
        m = len(b)
        for r in range(m):
            rot = b[r:] + b[:r]
            for bit in (0, 1):
                consider([bit] + rot, f"InsL({src},r={r},{bit})")
                consider(rot + [bit], f"InsR({src},r={r},{bit})")
        if idx_s < 2:
            for pos in range(1, m):
                for bit in (0, 1):
                    consider(b[:pos] + [bit] + b[pos:], f"InsPos({src},p={pos},{bit})")

    # 4. Del2 from target_n + 2 (endpoint trims on rotations of top 4)
    for _, b, src in db.get(target_n + 2, [])[:4]:
        m = len(b)
        for r in range(m):
            rot = b[r:] + b[:r]
            consider(rot[2:], f"Del2L({src},r={r})")
            consider(rot[:-2], f"Del2R({src},r={r})")
            consider(rot[1:-1], f"Del2LR({src},r={r})")

    # 5. Ins2 into target_n - 2 (endpoint extensions on rotations of top 4)
    for _, b, src in db.get(target_n - 2, [])[:4]:
        m = len(b)
        for r in range(m):
            rot = b[r:] + b[:r]
            for b1 in (0, 1):
                for b2 in (0, 1):
                    consider([b1, b2] + rot, f"Ins2L({src},r={r})")
                    consider(rot + [b1, b2], f"Ins2R({src},r={r})")
                    consider([b1] + rot + [b2], f"Ins2LR({src},r={r})")

    # 6. Rotated Legendre sequences (around optimal asymptotic shift ~0.221*p)
    p = _nearest_prime(target_n)
    leg = _legendre_bits(p)
    center_r = int(round(0.221 * p))
    for dr in range(-5, 6):
        r = (center_r + dr) % p
        rot = leg[r:] + leg[:r]
        if p >= target_n:
            consider(rot[:target_n], f"Leg(p={p},r={r})")
        else:
            pad_need = target_n - p
            consider(rot + rot[:pad_need], f"LegPad(p={p},r={r})")

    ranked = sorted(cands.values(), key=lambda x: x[0])
    return ranked


def build_seeds_for_N(target_n: int, top_k: int = 64, verbose: bool = True) -> Path:
    SEEDS_DIR.mkdir(parents=True, exist_ok=True)
    db = load_all_known_sequences()
    ranked = generate_candidates(target_n, db)[:top_k]
    out_path = SEEDS_DIR / f"seeds_N{target_n}.txt"
    lines = [bits_to_bitstring(b) for _, b, _ in ranked]
    out_path.write_text("\n".join(lines) + ("\n" if lines else ""))
    if verbose and ranked:
        top = ranked[0]
        mf = (target_n * target_n) / (2.0 * top[0])
        print(
            f"[build_seeds] N={target_n}: {len(ranked)} unique D4 seeds -> {out_path.name} "
            f"(best E={top[0]}, MF={mf:.5f}, src={top[2]})"
        )
    return out_path


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate cross-length physical seeds for LABS.")
    ap.add_argument("-N", type=int, required=True, help="Target sequence length")
    ap.add_argument("--top", type=int, default=64, help="Max seeds to save")
    args = ap.parse_args()
    build_seeds_for_N(args.N, top_k=args.top, verbose=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
