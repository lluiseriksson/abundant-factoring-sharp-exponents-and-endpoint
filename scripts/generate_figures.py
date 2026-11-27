"""
Generate 2 publication-grade 300-DPI figures for Paper 112 (Shunia arXiv:2611.34242v1).
"""

from __future__ import annotations

import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
import verify_abundant_factoring as v


def make_fig1() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.4,
        "xtick.labelsize": 9.2,
        "ytick.labelsize": 9.2,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.4), dpi=300)

    # Panel (a): Exponent J vs bit-length M = ceil(log2 n)
    ms = np.logspace(1.3, 3.6, 200)  # M from 20 to 4000 bits
    j_shunia = 48.0 * (1.0 + ms) ** 2
    j_2q = 4.0 * ms ** 2 + 31.0 * ms + 1.0
    j_3q = (48.0 * ms ** 2 + 636.0 * ms) / 19.0 + 1.0
    j_r2 = 4.0 * ms + 10.0

    ax1.loglog(ms, j_shunia, "-", color="#7f8c8d", linewidth=2.2,
               label=r"Shunia Thm 3.1: $J = 48(M+1)^2$")
    ax1.loglog(ms, j_2q, "--", color="#0072B2", linewidth=2.0,
               label=r"This work ($[q_1,2q_1]$): $4M^2 + 31M + 1$ ($12\times$)")
    ax1.loglog(ms, j_3q, "-", color="#009E73", linewidth=2.2,
               label=r"This work ($[q_1,3q_1]$): $\frac{48}{19}M^2 + \frac{636}{19}M$ ($19\times$)")
    ax1.loglog(ms, j_r2, "-.", color="#D55E00", linewidth=2.0,
               label=r"Bounded $\omega(n)=2$: $4M + 10$ (linear!)")

    ax1.annotate(r"$19\times$ smaller $J$" + "\n" + r"($361\times$ shorter queries!)",
                 xy=(1500, (48 * 1500**2) / 19), xytext=(220, 1.5e7),
                 arrowprops=dict(arrowstyle="->", color="#009E73", lw=1.2),
                 fontsize=8.3, fontweight="bold", color="#006b4f",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#eefaf5", ec="#009E73", alpha=0.9))

    ax1.set_xlabel(r"Input bit-length $M = \lceil \log_2 n \rceil$")
    ax1.set_ylabel(r"Required power exponent $J$")
    ax1.set_title("(a) 19× Exponent Contraction & Linear $\\omega(n)=2$ Collapse")
    ax1.grid(True, which="both", linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=7.9)

    # Panel (b): Universal rescaled factorial Vandermonde constants K_2(l) and K_3(l)
    ells = np.arange(1, 41)
    log2_k2 = [math.log2(float(v.k_const(int(e), 3, 4))) for e in ells]
    log2_k3 = [math.log2(float(v.k_const(int(e), 4, 6))) for e in ells]

    ax2.plot(ells, log2_k3, "o-", color="#009E73", markersize=3.8, linewidth=1.8,
             label=r"$\log_2 K_3(\ell)$ on $[q_1, 3q_1]$ (peak at $\ell=21$)")
    ax2.axhline(53.0, color="#009E73", linestyle="--", linewidth=1.1,
                label=r"Formal Lean 4 bound $K_3(\ell) < 2^{53}$ ($\forall \ell \geq 1$)")
    ax2.plot(ells, log2_k2, "s-", color="#0072B2", markersize=3.8, linewidth=1.8,
             label=r"$\log_2 K_2(\ell)$ on $[q_1, 2q_1]$ (peak at $\ell=13$)")
    ax2.axhline(31.0, color="#0072B2", linestyle="--", linewidth=1.1,
                label=r"Formal Lean 4 bound $K_2(\ell) < 2^{31}$ ($\forall \ell \geq 1$)")
    ax2.axhline(0.0, color="#444444", linestyle=":", linewidth=1.0)

    ax2.set_xlim(1, 40)
    ax2.set_ylim(-15, 64)
    ax2.set_xlabel(r"Recurrence order $\ell$")
    ax2.set_ylabel(r"$\log_2 K(\ell)$")
    ax2.set_title("(b) Super-Exponential Decay of Rescaled Vandermonde Factors")
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.93, fontsize=7.9)

    plt.tight_layout()
    out = ROOT / "figures" / "fig1_exponent_contraction_and_vandermonde.png"
    out.parent.mkdir(parents=True, exist_ok=True)
    plt.savefig(out, dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.3,
        "xtick.labelsize": 9.2,
        "ytick.labelsize": 9.2,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.4), dpi=300)

    # Panel (a): Lemma 3.2 sharpness (16*M vs our sharp max(2, M) vs actual exact failure boundary on w = 2*p)
    ps = np.array([5, 17, 31, 61, 127, 257, 509, 1021, 2039, 4093])
    ws = 2 * ps
    ms = np.array([(int(w) - 1).bit_length() for w in ws])
    last_fail = np.array([(int(p) - 1).bit_length() - 2 for p in ps])

    ax1.plot(ms, 16 * ms, "^--", color="#7f8c8d", linewidth=1.8, markersize=5,
             label=r"Shunia Lemma 3.2: $J = 16\lceil \log_2 n \rceil$")
    ax1.plot(ms, ms, "o-", color="#009E73", linewidth=2.1, markersize=5.5,
             label=r"This work (Thm 1a): $J = \max(2, \lceil \log_2 w \rceil)$ ($16\times$)")
    ax1.plot(ms, last_fail, "s:", color="#D55E00", linewidth=1.8, markersize=5,
             label=r"Exact failure threshold on $w = 2p$: $\lfloor\log_2 w\rfloor - 2$")
    ax1.fill_between(ms, 0, last_fail, color="#D55E00", alpha=0.14, label="Provably failing region")

    ax1.set_xlabel(r"Bit-length $M = \lceil \log_2 w \rceil$")
    ax1.set_ylabel(r"Normalization exponent $J$")
    ax1.set_title(r"(a) $16\times$ Sharp Threshold for $\varphi(w) = \lfloor w^{J+1}/\sigma(w^J) \rfloor$")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=7.9)

    # Panel (b): c = 1 endpoint scale comparison in |I(z) - 2| (smooth-PNT deficit vs RH oscillation scale)
    ys = np.logspace(4.0, 8.0, 200)  # y = sqrt(log z), asymptotic regime y >= 10^4
    smooth_def = 2.0 * (math.sqrt(2.0) - 1.0) / (ys * np.log(ys))
    rh_osc = 2.0 / (np.sqrt(ys) * np.log(ys))
    upper_err_rh = 2.0 * np.log(ys) / ys

    ax2.loglog(ys, rh_osc, "-", color="#009E73", linewidth=2.2,
               label=r"RH Mertens oscillation scale: $2/(\sqrt{y}\ln y)$")
    ax2.loglog(ys, upper_err_rh, ":", color="#0072B2", linewidth=1.9,
               label=r"Upper-cutoff error under RH: $2(\ln y) / y$")
    ax2.loglog(ys, smooth_def, "--", color="#D55E00", linewidth=2.0,
               label=r"Smooth-PNT deficit: $2(\sqrt{2}-1)/(y\ln y)$")

    ax2.fill_between(ys, upper_err_rh, rh_osc, where=(rh_osc >= upper_err_rh), color="#009E73", alpha=0.14,
                     label="Oscillation dominance $\\Rightarrow$ abundant $z$ at $c=1$")
    ax2.set_xlabel(r"Prime floor $y = \sqrt{\log z}$")
    ax2.set_ylabel(r"Magnitude in $|I(z) - 2|$")
    ax2.set_title(r"(b) Endpoint $c = 1$: Oscillation Dominance vs Smooth Deficit")
    ax2.grid(True, which="both", linestyle=":", alpha=0.45)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.93, fontsize=7.8)

    plt.tight_layout()
    out = ROOT / "figures" / "fig2_lemma32_and_c1_endpoint.png"
    out.parent.mkdir(parents=True, exist_ok=True)
    plt.savefig(out, dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("GENERATED_2_FIGURES_300DPI=OK")
