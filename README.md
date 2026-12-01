# Square-root thermal loss in parallel phase sensing with fully exposed probes

Erno Pirinen · 1 December 2026 · Edition 2.0.0

A small excited population in a thermal bath reduces the optimal local phase Fisher information per exposed qubit by a fraction of order √ν. This holds for every fixed total relaxation probability between zero and one half, with the wire-number limit taken first. The proof counts every wire that carries the phase reference and retains all terminal outcomes. The exact leading coefficient is open.

- [Read the paper](warm-phase-sensing.pdf)
- [Cite this edition](https://doi.org/10.5281/zenodo.24730259)
- [All editions on Zenodo](https://doi.org/10.5281/zenodo.24726866)
- [Versioned source, PDF and verification archive](https://github.com/eprnn/warm-phase-sensing/releases/tag/v2.0.0)

## Reproduce the results

The paper uses a mathematical channel model. It includes a separate 20,000-qubit example with an interval-certified lower bound for a specified terminal measurement.

1. Check the files with `sha256sum -c SHA256SUMS`.
2. Run `python3 -m venv .venv`, install the interval library with `.venv/bin/pip install -r checks/requirements.txt`, and run `.venv/bin/python verify.py`. The two standard-library calculations and the 220-bit Arb interval calculation are checked against the supplied reference output. See [numerical checks](checks/README.md).
3. Rebuild the formal supplement with Lean 4.24.0 and the pinned Mathlib revision using the [Lean project instructions](lean/README.md). [The strict replay](lean/CHECKED.txt) reports the source hashes and axiom dependencies. The supplement covers selected finite-matrix, statistical and limit statements. The manuscript supplies the physical coding and asymptotic achievability proofs.
4. To rebuild the PDF, run the following command from this directory with Tectonic 0.17.0. The figure is supplied as a vector PDF; the plotting source is `source/figure.py`. The archive contains the compiled paper for comparison.

```sh
TZ=UTC FORCE_SOURCE_DATE=1 SOURCE_DATE_EPOCH=1796155200 tectonic --outdir . source/warm-phase-sensing.tex
sha256sum -c SHA256SUMS
```

The [first edition](https://doi.org/10.5281/zenodo.24726867) proved the logarithmic slope of the deficit. This edition removes the logarithmic loss from the achievable bound, gives an all-outcome finite example, and adds a Lean supplement. [Rights](RIGHTS.md).
