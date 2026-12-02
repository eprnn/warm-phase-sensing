"""Render the rate window and phase-sensitivity benchmarks.

Run with Python and Matplotlib 3.11.2. The plotted entropy curves use
floating-point evaluation of the same four bath eigenvalues as the
interval replay. The shaded interval and horizontal guide values are
the separately certified choices.
"""

from math import log2, sqrt
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FormatStrFormatter, MultipleLocator


P = 2 / 5
NU = 1 / 20
ETA = 1 - P
H_STAR = 1 / (1 + sqrt(19))
BAND_HALF_WIDTH = 0.005
RATE = 4 / 25
THRESHOLD = 7 / 40

INK = "#162437"
MUTED = "#536477"
GRID = "#dbe2ea"
RECEIVER = "#075d89"
BATH = "#934026"
BAND = "#d8edf0"


def entropy(probabilities):
    """Shannon entropy of a probability vector, in bits."""
    return -sum(value * log2(value) for value in probabilities if value > 0)


def information(h):
    """Return receiver mutual information and purified-bath Holevo information."""
    up = P * NU
    down = P * (1 - NU)
    excited = h * up + (1 - h) * (1 - down)
    conditional = h * entropy((up, 1 - up)) + (1 - h) * entropy((down, 1 - down))

    # The no-jump block contributes two eigenvalues. The determinant
    # divided by the larger eigenvalue avoids subtractive cancellation.
    a = (1 - NU) * (h + (1 - h) * ETA)
    b = NU * (h * ETA + (1 - h))
    offdiag = sqrt(NU * (1 - NU) * ETA)
    large = (a + b + sqrt((a - b) ** 2 + 4 * offdiag**2)) / 2
    small = h * (1 - h) * up * down / large
    bath = entropy((h * up, (1 - h) * down, small, large))
    return entropy((excited, 1 - excited)) - conditional, bath - conditional


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9,
        "text.color": INK,
        "axes.labelcolor": INK,
        "axes.edgecolor": MUTED,
        "xtick.color": MUTED,
        "ytick.color": MUTED,
        "pdf.fonttype": 42,
    })
    figure, (window, sensing) = plt.subplots(
        1, 2, figsize=(8.5, 3.76), gridspec_kw={"width_ratios": [1.32, 1]}
    )
    figure.subplots_adjust(left=0.105, right=0.976, bottom=0.19, top=0.89, wspace=0.32)

    for axis in (window, sensing):
        axis.spines[["top", "right"]].set_visible(False)
        axis.tick_params(length=3, width=0.75)
        axis.set_axisbelow(True)

    left, right = 0.150, 0.225
    priors = [left + (right - left) * index / 300 for index in range(301)]
    receiver, bath = zip(*(information(h) for h in priors))
    window.axvspan(H_STAR - BAND_HALF_WIDTH, H_STAR + BAND_HALF_WIDTH, color=BAND, zorder=0)
    window.axvline(H_STAR, color="#54858d", lw=1, ls=(0, (1, 2)), zorder=1)
    window.plot(priors, receiver, color=RECEIVER, lw=2.2)
    window.plot(priors, bath, color=BATH, lw=2.2)
    window.axhline(THRESHOLD, color=MUTED, lw=1.15, ls=(0, (5, 2)))
    window.axhline(RATE, color=MUTED, lw=1.15, ls=(0, (1, 2)))

    label_box = {"facecolor": "white", "edgecolor": "none", "pad": 1.3}
    window.text(0.223, 0.2275, r"Receiver $I(X;Y)$", color=RECEIVER, ha="right")
    window.text(0.223, 0.1388, r"Bath $\chi(X;E)$", color=BATH, ha="right")
    window.text(0.223, THRESHOLD, r"Threshold $\gamma=0.175$", color=MUTED,
                ha="right", va="center", bbox=label_box, fontsize=8)
    window.text(0.223, RATE, r"List rate $r=0.160$", color=MUTED,
                ha="right", va="center", bbox=label_box, fontsize=8)
    window.text(H_STAR, 0.238, r"Certified $h_*\pm0.005$", color="#315e64",
                ha="center", va="center", fontsize=8, bbox=label_box)
    window.set(xlim=(left, right), ylim=(0.105, 0.245),
               xlabel=r"Ground-state population $h$", ylabel="Information per wire (bits)")
    window.xaxis.set_major_locator(FixedLocator([0.15, 0.17, 0.19, 0.21]))
    window.yaxis.set_major_locator(FixedLocator([0.12, 0.15, 0.18, 0.21, 0.24]))
    window.yaxis.set_major_formatter(FormatStrFormatter("%.2f"))
    window.grid(axis="y", color=GRID, lw=0.65)
    window.set_title("A   Coding window", loc="left", fontweight="bold", pad=10)

    up, down = P * NU, P * (1 - NU)
    even_ground = (1 - up) ** 2 + up**2
    even_excited = (1 - down) ** 2 + down**2
    pair_bound = 8 * ETA**2 / (
        sqrt(even_ground - ETA**2) + sqrt(even_excited - ETA**2)
    ) ** 2
    passive_ceiling = (4 * ETA / P) / (1 + 2 * sqrt(NU * (1 - NU)))
    values = (1.99484, pair_bound, passive_ceiling)
    titles = ("Finite pair lower bound", "Limiting pair score bound",
              "Asymptotic exposed optimum")
    positions = (2.12, 1.21, 0.30)
    sensing.barh(positions, values, height=0.33, color=("#7994a6", "#52758c", RECEIVER))
    for height, value, title, display in zip(
        positions, values, titles, (">1.99484", f"≈{pair_bound:.5f}", f"≈{passive_ceiling:.5f}")
    ):
        sensing.text(0.02, height + 0.27, title, va="bottom", fontsize=8.5)
        sensing.text(value - 0.08, height, display, color="white",
                     ha="right", va="center", fontsize=8.4, fontweight="bold")
    sensing.set(xlim=(0, 4.55), ylim=(0, 2.72), yticks=[],
                xlabel="Local Fisher information per physical qubit")
    sensing.xaxis.set_major_locator(MultipleLocator(1))
    sensing.grid(axis="x", color=GRID, lw=0.65)
    sensing.spines["left"].set_visible(False)
    sensing.set_title("B   Sensing benchmarks", loc="left", fontweight="bold", pad=10)

    output = Path(__file__).with_suffix(".pdf")
    figure.savefig(output, metadata={"Creator": "window-figure.py", "CreationDate": None,
                                      "ModDate": None})
    plt.close(figure)


if __name__ == "__main__":
    main()
