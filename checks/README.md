# Numerical checks

From this directory, run the two standard-library checks with CPython.

```sh
python -I verify.py
python -I verify_bounds.py
```

[EXPECTED-MEMORY.txt](EXPECTED-MEMORY.txt) gives the exact dual-rail matrix-unit,
flag probability and wire-count checks. [EXPECTED-BOUNDS.txt](EXPECTED-BOUNDS.txt)
gives the numerical evaluation of the Holevo-entropy bound and its cold
coefficient for three fixed relaxation probabilities. Those values use
floating-point arithmetic. Minor changes in the last displayed digit may
occur across platforms. The samples illustrate convergence of the two bounds.
The asymptotic metrology and coding guarantees are established in the paper.

The finite tilted-pair replay uses `python-flint==0.9.0` from
[requirements.txt](requirements.txt). Install it in an isolated environment
or from an offline wheel, then run

```sh
python -I verify_pairs.py
```

The replay uses 220-bit outward Arb arithmetic and produces
[EXPECTED-PAIRS.txt](EXPECTED-PAIRS.txt). It includes both silent double flips,
all terminal outcomes and all 20,000 physical wires in the finite rate.
The limiting value concerns the same tilted-pair score in the large-pair
limit. Neither value certifies optimal phase Fisher information over all
possible preparations and terminal measurements.

To regenerate the figure, run `python -I ../source/figure.py` with NumPy 2.5.5
and Matplotlib 3.11.2 (the tested versions). The script writes
`../source/deficit.pdf`. Once installed, the checks and plot run offline
without data files.
