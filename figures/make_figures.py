#!/usr/bin/env python3
"""Generate publication figures for bipartite Ramsey numbers BR(2, k).

Produces two compact PNG figures (each <= 150 KB) in the figures/ directory:
  1. br2k_bounds_landscape.png: 3-baseline bounds progression (k = 5..10)
     and the terminal edge-count contradiction window for BR(2, 9) <= 37.
  2. witness_matrices.png: The three Lean-verified lower-bound adjacency
     matrices for BR(2, 6) >= 19, BR(2, 7) = 25, and BR(2, 8) = 32.
"""

from pathlib import Path
import numpy as np
from PIL import Image
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
from matplotlib.lines import Line2D

FIG_DIR = Path(__file__).resolve().parent
REPO_ROOT = FIG_DIR.parent
WITNESS_DIR = REPO_ROOT / "certificates" / "witnesses"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 11,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
})


def make_bounds_figure():
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.2, 4.7), gridspec_kw={"width_ratios": [1.32, 1.0]}
    )
    fig.patch.set_facecolor("white")

    # Left panel: 3-baseline comparison for BR(2, k), k = 5..10
    ks = np.array([5, 6, 7, 8, 9, 10])
    ext_lo = np.array([17, 18, 25, 32, 33, 34])
    ext_hi = np.array([17, 25, 35, 44, 54, 65])
    prior_lo = np.array([17, 18, 25, 32, 34, 37])
    prior_hi = np.array([17, 22, 26, 32, 38, 44])
    new_lo = np.array([17, 19, 25, 32, 34, 37])
    new_hi = np.array([17, 22, 25, 32, 37, 44])

    y_pos = np.arange(len(ks))
    offset = 0.25

    # External published literature (top of each group after invert_yaxis)
    for i in range(len(ks)):
        y = y_pos[i] - offset
        if ext_lo[i] == ext_hi[i]:
            ax1.scatter([ext_lo[i]], [y], color="#94A3B8", s=44, zorder=4, marker="s")
        else:
            ax1.plot([ext_lo[i], ext_hi[i]], [y, y], color="#CBD5E1", lw=5.8, solid_capstyle="round", zorder=2)
            ax1.scatter([ext_lo[i], ext_hi[i]], [y, y], color="#64748B", s=22, zorder=3)

    # Prior public release (zenodo.25770140, middle of each group)
    for i in range(len(ks)):
        y = y_pos[i]
        if prior_lo[i] == prior_hi[i]:
            ax1.scatter([prior_lo[i]], [y], color="#2563EB", s=46, zorder=5, marker="D")
        else:
            ax1.plot([prior_lo[i], prior_hi[i]], [y, y], color="#93C5FD", lw=5.8, solid_capstyle="round", zorder=3)
            ax1.scatter([prior_lo[i], prior_hi[i]], [y, y], color="#1D4ED8", s=24, zorder=4)

    # This work (bottom of each group, new delta highlighted)
    annotations = {
        0: (17, "17 (control)"),
        1: (22, "[19, 22] (Lean lower >= 19)"),
        2: (25, "25 exact (Lean closed)"),
        3: (32, "32 exact (Lean verified)"),
        4: (37, "[34, 37] (Farkas upper <= 37)"),
        5: (44, "[37, 44] (unchanged)"),
    }
    for i in range(len(ks)):
        y = y_pos[i] + offset
        is_delta = i in (1, 2, 3, 4)
        col_line = "#0F766E" if is_delta else "#94A3B8"
        col_pt = "#B91C1C" if i in (2, 3) else ("#0F766E" if is_delta else "#64748B")
        if new_lo[i] == new_hi[i]:
            ax1.scatter([new_lo[i]], [y], color=col_pt, s=64, zorder=6, marker="o", edgecolor="white", linewidth=0.8)
        else:
            ax1.plot([new_lo[i], new_hi[i]], [y, y], color=col_line, lw=5.8, solid_capstyle="round", zorder=4)
            ax1.scatter([new_lo[i], new_hi[i]], [y, y], color=col_pt, s=28, zorder=5)
        x_txt, lbl = annotations[i]
        ax1.text(
            x_txt + 1.5,
            y + 0.02,
            lbl,
            va="center",
            ha="left",
            fontsize=8.0,
            color="#0F172A" if is_delta else "#475569",
            fontweight="bold" if i in (2, 3) else "normal",
        )

    ax1.set_yticks(y_pos)
    ax1.set_yticklabels([f"BR(2, {k})" for k in ks], fontweight="bold")
    ax1.invert_yaxis()
    ax1.set_xlim(14, 71)
    ax1.set_ylim(5.6, -0.6)
    ax1.set_xlabel("Order N of K(N, N)")
    ax1.set_title("A. Three-Baseline Progression for BR(2, k)")
    ax1.grid(axis="x", linestyle="--", alpha=0.35, color="#94A3B8")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    legend_handles = [
        Line2D([0], [0], color="#CBD5E1", lw=5.5, label="External literature (top)"),
        Line2D([0], [0], color="#93C5FD", lw=5.5, label="Prior release zenodo.25770140 (mid)"),
        Line2D([0], [0], color="#0F766E", lw=5.5, label="This work bounds (bottom)"),
        Line2D([0], [0], marker="o", color="w", markerfacecolor="#B91C1C", markersize=7.5, label="Exact Lean 4.36.0 proof"),
    ]
    ax1.legend(handles=legend_handles, loc="upper right", frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=7.6)

    # Right panel: BR(2, 9) <= 37 terminal contradiction window at 37 x 37
    edges = np.array([234, 235, 236, 237, 238])
    max_loss = np.array([1416, 1447, 1476, 1503, 1528])
    min_sq = np.array([1488, 1501, 1514, 1527, 1540])

    ax2.fill_between(edges, max_loss, min_sq, color="#FEE2E2", alpha=0.75, label="Infeasibility gap (contradiction)")
    ax2.plot(edges, min_sq, color="#B91C1C", lw=2.2, marker="o", markersize=5.5, label="Min col square sum Q(37, e)")
    ax2.plot(edges, max_loss, color="#0F766E", lw=2.2, marker="s", markersize=5.2, label="Max aggregate row loss")

    for e, lo, hi in zip(edges, max_loss, min_sq):
        gap = hi - lo
        if e == 238:
            ax2.annotate(
                f"-{gap}",
                xy=(e, (lo + hi) / 2),
                xytext=(238.36, 1534),
                ha="left",
                va="center",
                fontsize=7.8,
                fontweight="bold",
                color="#991B1B",
                arrowprops=dict(arrowstyle="-", color="#DC2626", lw=0.8),
                bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="#FCA5A5", lw=0.7),
            )
        else:
            ax2.annotate(
                f"-{gap}",
                xy=(e, (lo + hi) / 2),
                ha="center",
                va="center",
                fontsize=7.9,
                fontweight="bold",
                color="#991B1B",
                bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="#FCA5A5", lw=0.7),
            )

    # Mark e = 239 (degree 6 only -> total 222 < 239)
    ax2.axvline(239, color="#64748B", linestyle=":", lw=1.3)
    ax2.scatter([239], [1553], color="#B91C1C", s=38, zorder=5)
    ax2.text(
        238.80,
        1428,
        "e = 239:\ndeg 6 only\n(sum 222 < 239)",
        ha="right",
        va="bottom",
        fontsize=7.9,
        color="#334155",
        bbox=dict(boxstyle="round,pad=0.25", fc="#F8FAFC", ec="#CBD5E1", lw=0.8),
    )

    ax2.set_xticks([234, 235, 236, 237, 238, 239])
    ax2.set_xlim(233.5, 239.4)
    ax2.set_ylim(1402, 1572)
    ax2.set_xlabel("Red edge count e in 37 x 37 matrix")
    ax2.set_ylabel("Sum of squared column degrees")
    ax2.set_title("B. Terminal Exclusion for BR(2, 9) <= 37")
    ax2.grid(True, linestyle="--", alpha=0.35, color="#94A3B8")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=7.6)

    fig.tight_layout(w_pad=2.2)
    out = FIG_DIR / "br2k_bounds_landscape.png"
    fig.savefig(out, dpi=145, bbox_inches="tight")
    plt.close(fig)
    Image.open(out).convert("RGB").convert("P", palette=Image.Palette.ADAPTIVE, colors=256).save(out, optimize=True)
    print(f"Wrote {out} ({out.stat().st_size} bytes)")


def load_matrix(filename: str) -> np.ndarray:
    rows = (WITNESS_DIR / filename).read_text(encoding="ascii").splitlines()
    return np.array([[int(c) for c in row] for row in rows], dtype=np.uint8)


def make_witness_figure():
    specs = [
        ("best18_79.txt", "BR(2, 6) >= 19", "18 x 18, 79 red edges\nLean: Witness18.matrix (max blue 5)"),
        ("w7_24.txt", "BR(2, 7) = 25", "24 x 24, 120 red edges, cyclic\nLean: Witness24.matrix (max blue 6)"),
        ("w8_31.txt", "BR(2, 8) = 32", "31 x 31, 186 red edges, PG(2, 5)\nLean: pg (max blue 7)"),
    ]

    fig, axes = plt.subplots(1, 3, figsize=(10.8, 3.95))
    fig.patch.set_facecolor("white")

    cmap = matplotlib.colors.ListedColormap(["#F1F5F9", "#B91C1C"])

    for ax, (fname, title, subtitle) in zip(axes, specs):
        mat = load_matrix(fname)
        n = mat.shape[0]
        ax.imshow(mat, cmap=cmap, interpolation="nearest", vmin=0, vmax=1)
        ax.set_xticks(np.arange(-0.5, n, 1), minor=True)
        ax.set_yticks(np.arange(-0.5, n, 1), minor=True)
        ax.grid(which="minor", color="#CBD5E1", linewidth=0.35)
        ax.tick_params(which="minor", length=0)

        step = 3 if n == 18 else (4 if n == 24 else 5)
        ticks = list(range(0, n, step))
        ax.set_xticks(ticks)
        ax.set_yticks(ticks)
        ax.set_xlabel("Column index", fontsize=8.8)
        if fname == "best18_79.txt":
            ax.set_ylabel("Row index", fontsize=8.8)
        ax.set_title(f"{title}\n{subtitle}", fontsize=9.4, pad=7)

    legend_handles = [
        Patch(facecolor="#B91C1C", edgecolor="#7F1D1D", label="Red edge (1): K(2, 2)-free"),
        Patch(facecolor="#F1F5F9", edgecolor="#94A3B8", label="Blue edge (0): K(t, t)-free"),
    ]
    fig.legend(
        handles=legend_handles,
        loc="lower center",
        ncol=2,
        frameon=True,
        facecolor="white",
        edgecolor="#E2E8F0",
        fontsize=8.6,
        bbox_to_anchor=(0.5, -0.02),
    )

    fig.tight_layout(rect=[0, 0.06, 1, 1], w_pad=1.6)
    out = FIG_DIR / "witness_matrices.png"
    fig.savefig(out, dpi=145, bbox_inches="tight")
    plt.close(fig)
    Image.open(out).convert("RGB").convert("P", palette=Image.Palette.ADAPTIVE, colors=256).save(out, optimize=True)
    print(f"Wrote {out} ({out.stat().st_size} bytes)")


if __name__ == "__main__":
    make_bounds_figure()
    make_witness_figure()
