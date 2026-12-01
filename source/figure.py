#!/usr/bin/env python3
"""Plot the paper's analytic normalized-loss bounds at p = 2/5."""
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import LogLocator, NullFormatter


def entropy(probability, axis=None):
    return -np.sum(probability * np.log2(probability), axis=axis)


def certify_order():
    """Check rational inequalities for positivity on the entire plotted interval."""
    p = Fraction(2, 5)
    eta = 1 - p
    nu_max = Fraction(1, 20)
    s_max = eta + 2 * p**2 * nu_max * (1 - nu_max)
    # s and e = (s - eta)/(4s) are increasing up to nu = 1/2.
    assert nu_max < Fraction(1, 2)
    assert s_max < Fraction(5, 8)
    assert (s_max - eta) / (4 * s_max) < Fraction(1, 160)
    # H4(1-3e,e,e,e) < 3/80 + 3/20 = 3/16:
    # -(1-x) ln(1-x) <= x, ln(2) >= 1/2, and
    # -e log2(e) <= log2(160)/160 < 8/160.
    assert 160 < 2**8
    entropy_ceiling = Fraction(3, 80) + 3 * Fraction(8, 160)
    # q = s - 1/2 - s H4/2. With q > 0 and H2 >= 0,
    # upper - lower = (1 - lower) H2/(q + H2) >= 0.
    q_floor = eta - Fraction(1, 2) - Fraction(5, 8) * entropy_ceiling / 2
    assert q_floor == Fraction(53, 1280) > 0
    return q_floor


def bounds(nu):
    p = 2 / 5
    eta = 1 - p
    s = eta + 2 * p**2 * nu * (1 - nu)
    error = (s - eta) / (4 * s)
    weights = np.stack((1 - 3 * error, error, error, error))
    q = s - 0.5 - s * entropy(weights, axis=0) / 2
    h_star = np.sqrt(nu) / (np.sqrt(nu) + np.sqrt(1 - nu))
    h2 = entropy(np.stack((h_star, 1 - h_star)), axis=0)
    t = 2 * np.sqrt(nu * (1 - nu))
    lower = t / (1 + t)
    upper = lower + (1 - lower) * h2 / (q + h2)
    return lower, upper, q


def main():
    q_floor = certify_order()
    nu = np.geomspace(1e-8, 0.05, 4097)
    lower, upper, q = bounds(nu)
    np.testing.assert_array_less(float(q_floor), q)
    np.testing.assert_array_less(0, lower)
    np.testing.assert_array_less(lower, upper)
    np.testing.assert_array_less(upper, 1)

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8,
        "pdf.fonttype": 42,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })
    fig, ax = plt.subplots(figsize=(4.70, 2.85), layout="constrained")
    lower_color, upper_color = "#145C8E", "#A44B1F"
    ax.loglog(nu, lower, color=lower_color, linewidth=1.6)
    ax.loglog(nu, upper, color=upper_color, linewidth=1.6, linestyle=(0, (4, 2)))
    ax.fill_between(nu, lower, upper, color="#647588", alpha=0.11, linewidth=0)
    ax.set(xlim=(nu[0], nu[-1]), ylim=(1e-4, 1),
           xlabel=r"Bath excitation probability $\nu$",
           ylabel=r"Normalized loss $1-R_p(\nu)/C_p$")
    ax.set_xticks([1e-8, 1e-6, 1e-4, 1e-2])
    ax.yaxis.set_major_locator(LogLocator(base=10, subs=(1.0,)))
    ax.xaxis.set_minor_locator(LogLocator(base=10, subs=(1.0,)))
    ax.xaxis.set_minor_formatter(NullFormatter())
    ax.grid(which="major", color="#C9D0D8", linewidth=0.55, alpha=0.65)
    ax.set_axisbelow(True)
    ax.text(0.035, 0.94, r"$p=0.4$", transform=ax.transAxes, ha="left", va="top")

    for label, fn, index, displacement, color, vertical in [
        ("Achievability upper bound", upper, 1320, (1, -7), upper_color, "top"),
        ("Converse lower bound", lower, 2700, (1, -7), lower_color, "top"),
    ]:
        ax.annotate(label, (nu[index], fn[index]), xytext=displacement,
                    textcoords="offset points", color=color, va=vertical)
    output = Path(__file__).with_name("deficit.pdf")
    fig.savefig(output, metadata={"Title": "Analytic normalized loss bounds at p = 0.4",
                                  "CreationDate": None, "ModDate": None})
    print(f"q > {q_floor} over the interval; sampled min(q) = {q.min():.9f}")
    print(f"Endpoint bounds at nu = 0.05: {lower[-1]:.9f}, {upper[-1]:.9f}")


if __name__ == "__main__":
    main()
