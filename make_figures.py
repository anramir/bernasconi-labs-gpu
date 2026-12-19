#!/usr/bin/env python3
"""Generate 4 publication-grade vector PDF (and PNG) figures from verified JSON artifacts.

Every plotted value is derived programmatically from raw JSON logs and exact integer
evaluation via verify_labs.py. Figures are sized 1:1 to the manuscript text width
(6.35 in for A4 with 24 mm margins) using a colorblind-safe Okabe-Ito palette.
"""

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

# Pre-2025 ("Old E") energies published in Table II of Zhang et al. (arXiv:2504.00987v2)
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

# Colorblind-safe Okabe-Ito palette
OK_BLUE = "#0072B2"
OK_VERM = "#D55E00"
OK_GREEN = "#009E73"
OK_ORANGE = "#E69F00"
OK_SKY = "#56B4E9"
OK_PURPLE = "#CC79A7"
OK_GRAY = "#52606D"
OK_DARK = "#1F2933"

COL_W = 6.35  # inches (1:1 with A4 textwidth = 162 mm = 6.38 in)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 9.8,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.2,
    "xtick.labelsize": 9.0,
    "ytick.labelsize": 9.0,
    "legend.fontsize": 8.6,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "figure.facecolor": "white",
    "axes.facecolor": "#fbfcfe",
    "axes.edgecolor": "#cbd5e1",
    "axes.linewidth": 0.8,
    "savefig.facecolor": "white",
})


def _save_both(fig: plt.Figure, stem: str) -> None:
    fig.savefig(FIGS / f"{stem}.pdf")
    fig.savefig(FIGS / f"{stem}.png", dpi=300)
    plt.close(fig)


def fig1_merit_factors() -> None:
    cascade = json.loads((RECORDS / "cascade_summary.json").read_text())
    ns = [int(r["N"]) for r in cascade]
    pre_mf = [(n * n) / (2.0 * PRE_2025_E[n]) for n in ns]
    arxiv_mf = [(n * n) / (2.0 * BKV_2025[n]) for n in ns]
    our_mf = [(int(r["N"]) ** 2) / (2.0 * int(r["E"])) for r in cascade]
    deltas = [int(r["delta_E"]) for r in cascade]

    x = np.arange(len(ns))
    fig, ax = plt.subplots(figsize=(COL_W, 3.65))

    ax.plot(
        x, pre_mf, "o--", color="#9aa5b1", lw=1.2, ms=4.5,
        label="Pre-2025 literature (Table II baseline)",
    )
    ax.plot(
        x, arxiv_mf, "s-", color=OK_BLUE, lw=1.5, ms=4.8,
        label="Zhang et al. (2025), A100",
    )

    rec_idx = [i for i, d in enumerate(deltas) if d < 0]
    for i in rec_idx:
        ax.plot([x[i], x[i]], [arxiv_mf[i], our_mf[i]], color=OK_VERM, lw=1.9, zorder=4)
    ax.scatter(
        [x[i] for i in rec_idx],
        [our_mf[i] for i in rec_idx],
        s=58,
        color=OK_VERM,
        edgecolors="#7c2d12",
        linewidths=0.9,
        zorder=5,
        label="This work (4 new records, Lean 4 verified)",
    )

    # Carefully placed non-overlapping annotations (1:1 at 6.35 in width)
    offsets = {
        108: (-6, 46),
        114: (-4, -56),
        118: (-34, 22),
        119: (2, 19),
    }
    for i in rec_idx:
        n = ns[i]
        dx, dy = offsets[n]
        lbl = f"N={n}: E={cascade[i]['E']}\n({deltas[i]}, F={our_mf[i]:.4f})"
        ax.annotate(
            lbl,
            xy=(x[i], our_mf[i]),
            xytext=(dx, dy),
            textcoords="offset points",
            fontsize=7.3,
            fontweight="bold",
            color="#7c2d12",
            ha="center",
            va="center",
            bbox=dict(boxstyle="round,pad=0.22", fc="#fff5f0", ec=OK_VERM, lw=0.7),
            arrowprops=dict(arrowstyle="->", color=OK_VERM, lw=0.85, shrinkA=1, shrinkB=4),
        )

    ax.set_xticks(x)
    ax.set_xticklabels([str(n) for n in ns], rotation=40, ha="right")
    ax.set_xlabel("Sequence length $N$")
    ax.set_ylabel("Golay merit factor $F_N$")
    ax.set_ylim(7.48, 9.62)
    ax.grid(True, linestyle=":", alpha=0.65, color="#cbd5e1")
    ax.legend(loc="lower left", frameon=True, facecolor="white", edgecolor="#e2e8f0", fontsize=7.9)
    fig.tight_layout(pad=0.6)
    _save_both(fig, "fig1_merit_factor_records")


def fig2_autocorr_spectra() -> None:
    cascade = {int(r["N"]): r for r in json.loads((RECORDS / "cascade_summary.json").read_text())}
    targets = [108, 114, 118, 119]

    fig, axes = plt.subplots(2, 2, figsize=(COL_W, 4.45), sharey=True)
    for idx, (ax, n) in enumerate(zip(axes.flat, targets)):
        old_e, old_hx, _ = ARXIV_2504_00987_WITNESSES[n]
        old_bits = hex_to_bits(old_hx, n)
        _, c_old, _ = eval_labs(old_bits)

        new_bits = bitstring_to_bits(cascade[n]["bitstring"])
        new_e, c_new, _ = eval_labs(new_bits)

        lags = np.arange(1, n)
        c_old_sq = np.array(c_old) ** 2
        c_new_sq = np.array(c_new) ** 2

        ax.plot(lags, c_old_sq, color=OK_GRAY, lw=0.85, alpha=0.75, label=f"Prior (E={old_e})")
        ax.plot(lags, c_new_sq, color=OK_VERM, lw=0.95, alpha=0.95, label=f"New (E={new_e})")
        ax.fill_between(lags, 0, c_new_sq, color=OK_VERM, alpha=0.14)

        max_old = int(np.max(c_old_sq))
        max_new = int(np.max(c_new_sq))
        ax.set_title(
            f"$N={n}$ ($\\Delta E={new_e - old_e}$), $\\max C_k^2$: {max_old}$\\to${max_new}",
            fontsize=9.0,
            pad=4,
        )
        if idx >= 2:
            ax.set_xlabel("Lag $k$")
        if idx % 2 == 0:
            ax.set_ylabel("$C_k^2(S)$")
        ax.set_xlim(1, n - 1)
        ax.set_ylim(0, 96)
        ax.grid(True, linestyle=":", alpha=0.6, color="#cbd5e1")
        ax.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#e2e8f0",
                  fontsize=8.0, borderpad=0.3, handlelength=1.4)

    fig.tight_layout(pad=0.65, h_pad=0.9, w_pad=0.6)
    _save_both(fig, "fig2_autocorrelation_spectra")


def fig3_gb10_ablation() -> None:
    # 1. Load 5-seed N=68 (E=250) benchmark runs (zero-tableC + 2-flip polishing)
    v1_runs = [json.loads((ROOT / f"bench_68_s{s}.json").read_text()) for s in range(1, 6)]
    assert all(d["E"] == 250 for d in v1_runs)
    v1_times = [float(d["elapsed_s"]) for d in v1_runs]
    v1_rates = [float(d["neighbor_evals"]) / float(d["elapsed_s"]) / 1e9 for d in v1_runs]

    # 2. Load 5-seed D4-alignment ablation runs
    d0_runs = [json.loads((RECORDS / f"ablation_68_d4_0_s{s}.json").read_text()) for s in range(1, 6)]
    d1_runs = [json.loads((RECORDS / f"ablation_68_d4_1_s{s}.json").read_text()) for s in range(1, 6)]
    d0_times = [float(d["elapsed_s"]) for d in d0_runs]
    d1_times = [float(d["elapsed_s"]) for d in d1_runs]
    d0_rates = [float(d["neighbor_evals"]) / float(d["elapsed_s"]) / 1e9 for d in d0_runs]
    d1_rates = [float(d["neighbor_evals"]) / float(d["elapsed_s"]) / 1e9 for d in d1_runs]
    d0_solved = sum(1 for d in d0_runs if d["E"] == 250)
    d1_solved = sum(1 for d in d1_runs if d["E"] == 250)

    med_v1 = statistics.median(v1_times)
    med_d0 = statistics.median(d0_times)
    med_d1 = statistics.median(d1_times)

    # 3. Load sustained throughput strictly from JSONs
    c92 = json.loads((RECORDS / "cascade_p1_N92.json").read_text())
    rate_c92 = float(c92["neighbor_evals"]) / float(c92["elapsed_s"]) / 1e9

    c_rest = []
    for p in sorted(RECORDS.glob("cascade_p1_N*.json")):
        if p.name == "cascade_p1_N92.json":
            continue
        d = json.loads(p.read_text())
        c_rest.append(float(d["neighbor_evals"]) / float(d["elapsed_s"]) / 1e9)
    rate_crest = statistics.median(c_rest)

    sk123 = json.loads((RECORDS / "bench_skew_123.json").read_text())
    rate_sk123 = float(sk123["neighbor_evals"]) / float(sk123["elapsed_s"]) / 1e9

    sk237 = json.loads((RECORDS / "sokol_hunt_L237.json").read_text())
    rate_sk237 = float(sk237["neighbor_evals"]) / float(sk237["elapsed_s"]) / 1e9

    pq_rows = json.loads((RECORDS / "pq_hunt_summary.json").read_text())
    pq_peak_row = max(pq_rows, key=lambda r: float(r["neighbor_evals"]) / float(r["elapsed_s"]))
    pq_peak_n = int(pq_peak_row["N"])
    rate_pq_peak = float(pq_peak_row["neighbor_evals"]) / float(pq_peak_row["elapsed_s"]) / 1e9

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(COL_W, 3.35), gridspec_kw={"width_ratios": [1.0, 1.15]})

    # Panel (a): N=68 TTS & ablation
    labels = [
        "A100\n(ref.)",
        "Tabu+\n2-flip\n(5/5)",
        f"No $D_4$\nalign\n({d0_solved}/5)",
        f"$D_4$\nalign\n({d1_solved}/5)",
    ]
    medians = [5.15, med_v1, med_d0, med_d1]
    colors_a = [OK_GRAY, OK_GREEN, OK_BLUE, OK_VERM]

    bars = ax1.bar(np.arange(4), medians, color=colors_a, width=0.64, edgecolor=OK_DARK, linewidth=0.7)
    # Individual seeds: filled circle if solved (E=250), hollow triangle if censored at 30 s
    for idx_b, runs in [(1, v1_runs), (2, d0_runs), (3, d1_runs)]:
        offsets_x = np.linspace(-0.18, 0.18, len(runs))
        for ox, r in zip(offsets_x, runs):
            if r["E"] == 250:
                ax1.scatter(idx_b + ox, r["elapsed_s"], color=OK_DARK, s=16, zorder=5, alpha=0.88)
            else:
                ax1.scatter(idx_b + ox, r["elapsed_s"], marker="^", facecolors="white",
                            edgecolors=OK_DARK, s=22, linewidths=0.9, zorder=5)

    ax1.text(0, medians[0] + 0.8, f"{medians[0]:.2f} s", ha="center", va="bottom",
             fontweight="bold", fontsize=7.6, color=OK_DARK)
    ax1.text(1, max(v1_times) + 1.0, f"med.\n{medians[1]:.2f} s", ha="center", va="bottom",
             fontweight="bold", fontsize=7.4, color=OK_DARK)
    ax1.text(2, max(d0_times) + 1.0, f"med.\n{medians[2]:.2f} s", ha="center", va="bottom",
             fontweight="bold", fontsize=7.4, color=OK_DARK)
    ax1.text(3, max(d1_times) + 1.3, f"med.\n{medians[3]:.2f} s", ha="center", va="bottom",
             fontweight="bold", fontsize=7.4, color=OK_DARK)

    # Compact legend for seed markers
    from matplotlib.lines import Line2D
    h_sol = Line2D([0], [0], marker="o", color="w", markerfacecolor=OK_DARK, markersize=4.5, label="Solved")
    h_cen = Line2D([0], [0], marker="^", color="w", markerfacecolor="white",
                   markeredgecolor=OK_DARK, markersize=5.0, markeredgewidth=0.9, label="Censored (30 s)")
    ax1.legend(handles=[h_sol, h_cen], loc="upper left", frameon=True,
               facecolor="white", edgecolor="#e2e8f0", fontsize=7.1, handletextpad=0.3, borderpad=0.3)

    ax1.axhline(5.15, color=OK_GRAY, linestyle="--", lw=0.9, alpha=0.75)
    ax1.set_xticks(np.arange(4))
    ax1.set_xticklabels(labels, fontsize=7.6)
    ax1.set_ylabel("Time-to-solution (s)")
    ax1.set_ylim(0, 38)
    ax1.grid(True, axis="y", linestyle=":", alpha=0.65)
    ax1.set_title("(a) $N=68$ TTS & $D_4$ ablation", fontsize=9.2, pad=5)

    # Panel (b): Sustained CUDA throughput derived from JSONs
    eng_names = [
        "Cascade ($N=92$)",
        "Clean, no $D_4$ ($N=68$)",
        "Clean, $D_4$ ($N=68$)",
        "Tabu+2-flip ($N=68$)",
        "Cascade ($N=98$–$120$)",
        "Skew SAW ($L=123$)",
        "Skew SAW ($L=237$)",
        f"PQ flood ($N={pq_peak_n}$ peak)",
    ]
    rates = [
        rate_c92,
        statistics.median(d0_rates),
        statistics.median(d1_rates),
        statistics.median(v1_rates),
        rate_crest,
        rate_sk123,
        rate_sk237,
        rate_pq_peak,
    ]
    ecolors = [OK_GREEN, OK_BLUE, OK_SKY, OK_GREEN, "#007a5a", OK_PURPLE, "#99577c", OK_ORANGE]

    y = np.arange(len(eng_names))
    ebars = ax2.barh(y, rates, color=ecolors, height=0.62, edgecolor=OK_DARK, linewidth=0.65)
    for b, r in zip(ebars, rates):
        ax2.text(r + 0.09, b.get_y() + b.get_height() / 2.0, f"{r:.2f}",
                 va="center", fontweight="bold", fontsize=8.0, color=OK_DARK)

    ax2.set_yticks(y)
    ax2.set_yticklabels(eng_names, fontsize=7.9)
    ax2.invert_yaxis()
    ax2.set_xlabel("Throughput ($10^9$ evals/s)")
    ax2.set_xlim(0, 6.2)
    ax2.grid(True, axis="x", linestyle=":", alpha=0.65)
    ax2.set_title("(b) Sustained GB10 throughput", fontsize=9.2, pad=5)

    fig.tight_layout(pad=0.6, w_pad=0.9)
    _save_both(fig, "fig3_gb10_ablation")


def fig4_pq_flooding() -> None:
    pq = json.loads((RECORDS / "pq_hunt_summary.json").read_text())
    ns = [int(r["N"]) for r in pq]
    uniq_m = [float(r["unique_states"]) / 1e6 for r in pq]
    hams = [int(r["d4_hamming_vs_arxiv"]) for r in pq]
    is_rec = [bool(r["is_new_record"]) for r in pq]

    x = np.arange(len(ns))
    fig, ax1 = plt.subplots(figsize=(COL_W, 3.45))

    bar_colors = [OK_VERM if rec else OK_BLUE for rec in is_rec]
    b_rec = ax1.bar(
        x, uniq_m, color=bar_colors, alpha=0.84, width=0.64,
        edgecolor=OK_DARK, linewidth=0.65,
    )

    # Dummy legend handles for bar colors
    from matplotlib.patches import Patch
    h_tie = Patch(facecolor=OK_BLUE, edgecolor=OK_DARK, alpha=0.84, label="Tied BKV (12/16)")
    h_new = Patch(facecolor=OK_VERM, edgecolor=OK_DARK, alpha=0.84, label="New record (4/16)")

    ax1.set_xticks(x)
    ax1.set_xticklabels([str(n) for n in ns], rotation=40, ha="right")
    ax1.set_xlabel("Sequence length $N$")
    ax1.set_ylabel("Unique 4-fold states in 60 s ($10^6$)")
    ax1.set_ylim(0, 770)
    ax1.grid(True, axis="y", linestyle=":", alpha=0.6, color="#cbd5e1")

    ax2 = ax1.twinx()
    l_ham = ax2.plot(
        x, hams, "D-", color=OK_DARK, ms=4.6, lw=1.25,
        label="Min. $D_4$ Hamming dist. vs. prior BKV",
    )[0]
    ax2.set_ylabel("Min. $D_4$ Hamming distance (bits)")
    ax2.set_ylim(-5, 72)

    for i, rec in enumerate(is_rec):
        if rec:
            dy = -16 if ns[i] == 114 else 10
            ax2.annotate(
                f"d={hams[i]}",
                xy=(x[i], hams[i]),
                xytext=(0, dy),
                textcoords="offset points",
                ha="center",
                va="center",
                fontsize=7.6,
                fontweight="bold",
                color="#7c2d12",
                bbox=dict(boxstyle="round,pad=0.16", fc="white", ec=OK_VERM, alpha=0.95, lw=0.7),
            )

    total_b = sum(uniq_m) / 1000.0
    ax1.set_title(f"Unified-memory PQ flooding: {total_b:.2f}B unique states across $N\\in[92,120]$",
                  fontsize=9.4, pad=5)
    ax1.legend(
        handles=[h_tie, h_new, l_ham],
        loc="upper left",
        ncol=2,
        frameon=True,
        facecolor="white",
        edgecolor="#e2e8f0",
        fontsize=7.8,
        columnspacing=1.0,
    )

    fig.tight_layout(pad=0.6)
    _save_both(fig, "fig4_pq_basin_flooding")


def main() -> int:
    fig1_merit_factors()
    fig2_autocorr_spectra()
    fig3_gb10_ablation()
    fig4_pq_flooding()
    print("Generated all 4 vector PDF and PNG figures in", FIGS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
