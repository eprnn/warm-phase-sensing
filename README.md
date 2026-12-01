# The cold-limit exponent for parallel phase sensing in a thermal bath

Erno Pirinen · 1 December 2026 · v1.0.0

This preprint studies local phase estimation with one parallel layer of generalized amplitude damping at fixed relaxation probability `p` in the range `0 < p < 1/2`. Every physical qubit is exposed and counted, including the wires used for quantum memory. The paper proves that the relative loss in optimal Fisher information per qubit has logarithmic slope 1/2 as the bath population approaches zero. The upper and lower bounds on that loss differ by a logarithmic factor.

- [Preprint PDF](warm-phase-sensing.pdf)
- [Source and checks archive](warm-phase-sensing-source-and-checks.zip)
- [Zenodo edition DOI](https://doi.org/10.5281/zenodo.24726867)
- [GitHub release v1.0.0](https://github.com/eprnn/warm-phase-sensing/releases/tag/v1.0.0)

## Verify the release

From the repository root, run the file integrity check and the Python standard-library replay.

```sh
sha256sum -c SHA256SUMS
python3 -I -B checks/verify.py | diff -u checks/EXPECTED.txt -
```

The Python check verifies the dual-rail channel on all four logical matrix units, the retained and erased probabilities, and the hashing-rate calibration at the specified cases. The cold-limit exponent follows from the analytical proof in the paper.

## Build the paper

The repository includes the LaTeX source and the vector figure used for typesetting. Build with Tectonic.

```sh
(cd source && TZ=UTC SOURCE_DATE_EPOCH=1796148043 FORCE_SOURCE_DATE=1 tectonic warm-phase-sensing.tex)
sha256sum source/warm-phase-sensing.pdf
```

The command reproduced the release PDF byte for byte with Tectonic 0.17.0. Compare its SHA-256 with the entry for `warm-phase-sensing.pdf` in `SHA256SUMS`. Add `-C` to build offline with a populated bundle cache. To regenerate the vector figure separately, run `python3 source/figure.py` from the repository root with NumPy and Matplotlib installed. This writes `source/deficit.pdf`.

See [RIGHTS.md](RIGHTS.md) for the rights terms.
