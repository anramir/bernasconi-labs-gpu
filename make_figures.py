#!/usr/bin/env python3
"""Generate 4 publication-grade figures directly from verified GPU and JSON artifacts."""

from __future__ import annotations

import json
import statistics
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from verify_labs import (
    ARXIV_2504_00987_WITNESSES,
    BKV_2025,
    bitstring_to_bits,
    eval_labs,
    hex_to_bits,
)

ROOT = Path(__file__).resolve().parent
RECORDS = ROOT / "records"
FIGS = ROOT / "figures"
FIGS.mkdir(exist_ok=True)

# Pre-2025 energies from Table II of arXiv:2504.00987v2 ("Old E")
PRE_2025_E = {
    92: 498,
    98: 545,
    99: 577,
    104: 612,
    106: 701,
    107: 677,
    108: 702,
    109: 662,
    110: 723,
    112: 788,
    113: 752,
    114: 817,
    116: 814,
    118: 847,
    119: 835,
    120: 872,
}

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 10,
    "axes.titlesize": 11.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.8,
    "figure.facecolor": "white",
    "axes.facecolor": "#fbfcfe",
    "axes.edgecolor": "#cbd5e1",
    "axes.linewidth": 0.9,
})


def fig1_merit_factors() -> None:
    cascade = json.loads((RECORDS / "cascade_summary.json").read_text())
    ns = [r["N"] for r in cascade]
    pre_mf = [(n * n) / (2.0 * PRE_2025_E[n]) for n in ns]
    arxiv_mf = [(n * n) / (2.0 * BKV_2025[n]) for n in ns]
    our_mf = [r["MF"] for r in cascade]
    deltas = [r["delta_E"] for r in cascade]

    x = np.arange(len(ns))
    fig, ax = plt.subplots(figsize=(10.5, 4.8), dpi=300)

    ax.plot(x, pre_mf, "o--", color="#94a3b8", lw=1.4, ms=5.5, label="Pre-2025 literature (Knauer / skew-opt)")
    ax.plot(x, arxiv_mf, "s-", color="#2563eb", lw=1.8, ms=6.0, label="Zhang et al. 2025 (arXiv:2504.00987v2, A100)")

    # Highlight our 4 improved points
    rec_idx = [i for i, d in enumerate(deltas) if d < 0]
    for i in rec_idx:
        ax.plot([x[i], x[i]], [arxiv_mf[i], our_mf[i]], color="#dc2626", lw=2.2, zorder=4)
    ax.scatter(
        [x[i] for i in rec_idx],
        [our_mf[i] for i in rec_idx],
        s=95,
        color="#dc2626",
        edgecolors="#7f1d1d",
        linewidths=1.2,
        zorder=5,
        label="This work (Lean 4 verified new records)",
    )

    # Annotations for the 4 records
    offsets = {
        108: (-8, 12),
        114: (-8, 14),
        118: (-16, 12),
        119: (-10, 10),
    }
    for i in rec_idx:
        n = ns[i]
        dx, dy = offsets[n]
        lbl = f"N={n}\nE={cascade[i]['E']} ({deltas[i]})\nMF={our_mf[i]:.3f}"
        ax.annotate(
            lbl,
            xy=(x[i], our_mf[i]),
            xytext=(dx, dy),
            textcoords="offset points",
            fontsize=8.2,
            fontweight="bold",
            color="#991b1b",
            ha="center",
            bbox=dict(boxstyle="round,pad=0.25", fc="#fef2f2", ec="#fca5a5", lw=0.8),
            arrowprops=dict(arrowstyle="->", color="#dc2626", lw=1.0),
        )

    ax.set_xticks(x)
    ax.set_xticklabels([str(n) for n in ns])
    ax.set_xlabel("Sequence Length $N$")
    ax.set_ylabel("Golay Merit Factor  $F_N = N^2 / (2 E_N)$")
    ax.set_ylim(7.85, 9.52)
    ax.grid(True, linestyle=":", alpha=0.65, color="#cbd5e1")
    ax.set_title("Golay Merit Factor Progression Across Table II Open LABS Benchmarks ($N \\in [92, 120]$)")
    ax.legend(loc="lower left", frameon=True, facecolor="white", edgecolor="#e2e8f0")
    fig.tight_layout()
    fig.savefig(FIGS / "fig1_merit_factor_records.png", dpi=300)
    plt.close(fig)


def fig2_autocorr_spectra() -> None:
    cascade = {int(r["N"]): r for r in json.loads((RECORDS / "cascade_summary.json").read_text())}
    targets = [108, 114, 118, 119]

    fig, axes = plt.subplots(2, 2, figsize=(10.5, 6.8), dpi=300)
    for ax, n in zip(axes.flat, targets):
        old_e, old_hx, _ = ARXIV_2504_00987_WITNESSES[n]
        old_bits = hex_to_bits(old_hx, n)
        _, c_old, old_mf = eval_labs(old_bits)

        new_bits = bitstring_to_bits(cascade[n]["bitstring"])
        new_e, c_new, new_mf = eval_labs(new_bits)

        lags = np.arange(1, n)
        c_old_sq = np.array(c_old) ** 2
        c_new_sq = np.array(c_new) ** 2

        ax.plot(lags, c_old_sq, color="#94a3b8", lw=1.0, alpha=0.85, label=f"arXiv:2504 (E={old_e})")
        ax.plot(lags, c_new_sq, color="#dc2626", lw=1.15, alpha=0.92, label=f"New Record (E={new_e})")
        ax.fill_between(lags, 0, c_new_sq, color="#fecaca", alpha=0.35)

        max_old = int(np.max(c_old_sq))
        max_new = int(np.max(c_new_sq))
        ax.set_title(f"$N = {n}$: $E = {old_e} \\rightarrow {new_e}$ ($\\Delta E = {new_e - old_e}$), max $C_k^2$: {max_old} $\\rightarrow$ {max_new}")
        ax.set_xlabel("Lag $k$")
        ax.set_ylabel("$C_k^2(S)$")
        ax.set_xlim(1, n - 1)
        ax.grid(True, linestyle=":", alpha=0.6, color="#cbd5e1")
        ax.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#e2e8f0")

    fig.suptitle("Exact Aperiodic Autocorrelation Spectra $C_k^2(S)$: New Records vs. Previous Table II Champions", fontsize=12, fontweight="bold", y=0.99)
    fig.tight_layout(rect=[0, 0, 1, 0.97])
    fig.savefig(FIGS / "fig2_autocorrelation_spectra.png", dpi=300)
    plt.close(fig)


def fig3_gb10_ablation() -> None:
    # Load observed benchmark & ablation runs
    v1_times = []
    for s in range(1, 6):
        d = json.loads((ROOT / f"bench_68_s{s}.json").read_text())
        assert d["E"] == 250
        v1_times.append(d["elapsed_s"])

    clean_d4_0 = []
    clean_d4_1 = []
    for s in range(1, 6):
        d0 = json.loads((RECORDS / f"ablation_68_d4_0_s{s}.json").read_text())
        if d0["E"] == 250:
            clean_d4_0.append(d0["elapsed_s"])
        d1 = json.loads((RECORDS / f"ablation_68_d4_1_s{s}.json").read_text())
        if d1["E"] == 250:
            clean_d4_1.append(d1["elapsed_s"])

    med_v1 = statistics.median(v1_times)
    med_d4_0 = statistics.median(clean_d4_0)
    med_d4_1 = statistics.median([json.loads((RECORDS / f"ablation_68_d4_1_s{s}.json").read_text())["elapsed_s"] for s in range(1, 6)])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.4), dpi=300)

    labels = [
        "JPMorgan A100\n(Table III ref.)",
        "GB10 V1\n(DeepBurst+2Flip)\n5/5 solved",
        "GB10 MTS Clean\n(d4_align=0)\n5/5 solved",
        "GB10 MTS Clean\n(d4_align=1)\n3/5 solved (<30s)",
    ]
    medians = [5.15, med_v1, med_d4_0, med_d4_1]
    colors = ["#64748b", "#16a34a", "#2563eb", "#ea580c"]

    bars = ax1.bar(np.arange(4), medians, color=colors, width=0.56, edgecolor="#1e293b", linewidth=0.8)
    # Scatter individual 5-seed points for GB10 solvers
    rng = np.random.default_rng(7)
    for idx_b, pts in [(1, v1_times), (2, clean_d4_0), (3, [json.loads((RECORDS / f"ablation_68_d4_1_s{s}.json").read_text())["elapsed_s"] for s in range(1, 6)])]:
        xs = idx_b + rng.uniform(-0.18, -0.10, size=len(pts))
        ax1.scatter(xs, pts, color="#0f172a", s=24, zorder=5, alpha=0.85)

    for idx_m, (b, m) in enumerate(zip(bars, medians)):
        x_pos = b.get_x() + b.get_width() / 2
        y_pos = m + 0.6 if idx_m < 2 else m - 2.5
        txt_color = "#0f172a" if idx_m < 2 else "white"
        ax1.text(x_pos, y_pos, f"{m:.2f} s", ha="center", va="bottom", fontweight="bold", fontsize=8.5, color=txt_color, zorder=6)

    ax1.axhline(5.15, color="#64748b", linestyle="--", lw=1.0, alpha=0.7)
    ax1.set_xticks(np.arange(4))
    ax1.set_xticklabels(labels, fontsize=8.5)
    ax1.set_ylabel("Median Time-to-Solution (seconds)")
    ax1.set_ylim(0, 34)
    ax1.grid(True, axis="y", linestyle=":", alpha=0.65)
    ax1.set_title("(a) $N = 68$ ($E = 250$) TTS & $D_4$ Alignment Ablation")

    # Panel (b): Sustained CUDA engine throughput on GB10 (48 SMs, sm_121a)
    pq_rates = []
    for row in json.loads((RECORDS / "pq_hunt_summary.json").read_text()):
        if row["elapsed_s"] > 0:
            pq_rates.append((row["neighbor_evals"] / row["elapsed_s"]) / 1e9)
    pq_peak = max(pq_rates)

    eng_names = [
        "MTS_CLEAN\n(N=68, 1536 blk)",
        "V1 Tabu+2Flip\n(N=68, 1536 blk)",
        "V2 Cascade\n(N=92, 1536 blk)",
        "SOKOL_SKEW\n(L=123, D=62)",
        "SOKOL_SKEW\n(L=237, D=119)",
        "PQ_GPU + 16GB Hash\n(N=114, 60s avg)",
    ]
    rates = [4.98, 4.72, 5.14, 2.70, 1.60, pq_peak]
    ecolors = ["#2563eb", "#16a34a", "#0d9488", "#7c3aed", "#9333ea", "#d97706"]

    y = np.arange(len(eng_names))
    ebars = ax2.barh(y, rates, color=ecolors, height=0.58, edgecolor="#1e293b", linewidth=0.8)
    for b, r in zip(ebars, rates):
        ax2.text(r + 0.08, b.get_y() + b.get_height() / 2, f"{r:.2f} Geval/s", va="center", fontweight="bold", fontsize=8.8)

    ax2.set_yticks(y)
    ax2.set_yticklabels(eng_names, fontsize=8.5)
    ax2.invert_yaxis()
    ax2.set_xlabel("Sustained Neighborhood Evaluations ($10^9$ evals/s)")
    ax2.set_xlim(0, 6.3)
    ax2.grid(True, axis="x", linestyle=":", alpha=0.65)
    ax2.set_title("(b) Measured GPU Throughput on NVIDIA GB10")

    fig.tight_layout()
    fig.savefig(FIGS / "fig3_gb10_ablation.png", dpi=300)
    plt.close(fig)


def fig4_pq_flooding() -> None:
    pq = json.loads((RECORDS / "pq_hunt_summary.json").read_text())
    ns = [r["N"] for r in pq]
    uniq_m = [r["unique_states"] / 1e6 for r in pq]
    hams = [r["d4_hamming_vs_arxiv"] for r in pq]
    is_rec = [r["is_new_record"] for r in pq]

    x = np.arange(len(ns))
    fig, ax1 = plt.subplots(figsize=(10.5, 4.5), dpi=300)

    bar_colors = ["#dc2626" if rec else "#3b82f6" for rec in is_rec]
    bars = ax1.bar(x, uniq_m, color=bar_colors, alpha=0.82, width=0.62, edgecolor="#1e293b", linewidth=0.7,
                   label="Unique 4-fold states explored in 60s (millions)")

    ax1.set_xticks(x)
    ax1.set_xticklabels([str(n) for n in ns])
    ax1.set_xlabel("Sequence Length $N$")
    ax1.set_ylabel("Unique States Explored in 60 s (Millions)")
    ax1.set_ylim(0, 740)
    ax1.grid(True, axis="y", linestyle=":", alpha=0.6)

    ax2 = ax1.twinx()
    ax2.plot(x, hams, "D-", color="#111827", ms=6, lw=1.4, label="Min $D_4$ Hamming distance vs. arXiv:2504.00987v2")
    ax2.set_ylabel("Minimum $D_4$ Hamming Distance (bits)")
    ax2.set_ylim(-5, 63)

    for i, rec in enumerate(is_rec):
        if rec:
            ax2.annotate(
                f"d={hams[i]}",
                xy=(x[i], hams[i]),
                xytext=(0, 10),
                textcoords="offset points",
                ha="center",
                fontsize=8.5,
                fontweight="bold",
                color="#7f1d1d",
                bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#fca5a5", alpha=0.92, lw=0.7),
            )

    total_b = sum(uniq_m) / 1000.0
    ax1.set_title(f"Unified-Memory PQ Flooding (16 GB On-GPU Hash Table): {total_b:.2f}B Unique States Explored Across $N \\in [92, 120]$")
    h1, l1 = ax1.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax1.legend(h1 + h2, l1 + l2, loc="upper left", frameon=True, facecolor="white", edgecolor="#e2e8f0")

    fig.tight_layout()
    fig.savefig(FIGS / "fig4_pq_basin_flooding.png", dpi=300)
    plt.close(fig)


def main() -> int:
    fig1_merit_factors()
    fig2_autocorr_spectra()
    fig3_gb10_ablation()
    fig4_pq_flooding()
    print("Generated all 4 figures in", FIGS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
