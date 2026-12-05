# Attaining the passive-reference limit in thermal phase sensing with fully exposed probes

Erno Pirinen · 2 December 2026 · Edition 3.0.0

For a prescribed mean ground occupation, fully exposed probes attain the assisted rate at that occupation whenever a computational word has a strict receiver-over-bath information advantage. At fixed total relaxation below one half, fully exposed parallel sensors reach the ideal passive-reference phase information per qubit for every sufficiently small positive bath population. Their loss relative to the cold limit is twice the square root of the bath population to leading order. One independently certified operating point is total relaxation 0.4 and bath population 0.05. Its exact asymptotic rate is approximately 4.178593. The finite squeezed-pair readout in the paper guarantees 1.99484 per qubit at the same operating point.

![Two-panel comic strip titled "Alice, Bob & Friends: Warm Phase Sensing": Panel 1 (SQUARE-ROOT THERMAL LOSS) shows Maxwell's Demon turning up a Bath nu > 0 dial beside a chalkboard plot showing Loss ~ 2 sqrt(nu) rising steeply above linear nu while Eve points out the square-root scaling; Panel 2 (FULLY EXPOSED PROBES) shows Alice, Bob, and Victor (holding a certified checkmark clipboard) beside fully exposed parallel probes in a warm cloud (p = 0.4, nu = 0.05) and a monitor reading Limit approx 4.18 and Finite pair: 1.995, noting that fully exposed parallel probes reach the passive-reference limit.](comic/warm-phase-sensing.png)

*AI-generated illustration of the result (not part of the paper) — see [Edition v3.0.0](https://github.com/eprnn/warm-phase-sensing/releases/tag/v3.0.0) and [Zenodo](https://doi.org/10.5281/zenodo.24739901).*

- [Paper PDF](warm-phase-sensing.pdf)
- [Source-and-checks archive](warm-phase-sensing-source-and-checks.zip)
- [Cite this edition](https://doi.org/10.5281/zenodo.24739901)
- [All editions on Zenodo](https://doi.org/10.5281/zenodo.24726866)
- [GitHub release](https://github.com/eprnn/warm-phase-sensing/releases/tag/v3.0.0)

The [preceding public edition](https://doi.org/10.5281/zenodo.24730259) proved the order of the thermal loss using separate exposed memory.

## Reproduce the results

1. From this repository or the extracted archive, run `sha256sum -c SHA256SUMS` to check the PDF, source, verifiers and their expected outputs. In this repository, RELEASE-SHA256.txt covers the two release assets.
2. Create a virtual environment with `python3 -m venv .venv`, install the pinned dependency with `.venv/bin/python -m pip install -r checks/requirements.txt`, and run `.venv/bin/python -I -B verify.py`. The five scripts compare against the included expected output. The fixed-mean replay certifies two prescribed ground populations and the sign of the information difference at the assisted optimum. A separate replay covers the full displayed population interval at 40% relaxation. The other checks reproduce the charged-memory comparison and finite squeezed-pair protocol. [Numerical methods](checks/README.md)
3. The formal project pins Lean 4.24.0 and a specific Mathlib revision. Follow [the formalization and build instructions](lean/README.md). [The strict replay](lean/CHECKED.txt) lists the declarations checked and their axiom dependencies. These finite risk and entropy proofs complement the manuscript's coding and metrology arguments.
4. The vector figure is included in `source/window-figure.pdf`. Regenerate it with `python source/window-figure.py` using Matplotlib 3.11.2. The plotted curves illustrate the closed-form spectra; the separate interval program certifies the numerical inequalities.
5. The reviewed PDF was built with Tectonic **0.16.9** and the [v33 TeX bundle](https://relay.fullyjustified.net/default_bundle_v33.tar). Tectonic identifies the bundle as `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. With this bundle cached, run the following from the archive root. The command writes the rebuilt PDF to a separate directory and compares it with the included paper.

```sh
mkdir -p rebuilt
TZ=UTC FORCE_SOURCE_DATE=1 SOURCE_DATE_EPOCH=1796162400 \
  tectonic --only-cached --keep-logs --outdir rebuilt source/warm-phase-sensing.tex
cmp warm-phase-sensing.pdf rebuilt/warm-phase-sensing.pdf
```

The theorem allows ideal entangled preparation and a joint terminal measurement at known channel parameters. It provides asymptotic existence. The included numerical work uses the channel model and contains no experimental measurements. [Rights](RIGHTS.md)
