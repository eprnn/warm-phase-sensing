# Numerical checks

## Replay the suite

With CPython and `python-flint==0.9.0` installed, run from the repository root

```sh
python -I -B verify.py
```

All five scripts run in the current Python environment with assertions
enabled. The runner compares their stdout byte for byte with the supplied
expected output files and exits nonzero if a check fails or its output
differs. Install the pinned dependency from `checks/requirements.txt`,
or from a compatible offline wheel. The checks use no downloads or data
outside this repository.

## Fixed-bath coding window

[EXPECTED-WINDOW.txt](EXPECTED-WINDOW.txt) records the certified center
intervals at total relaxation (p=2/5) and excited bath fraction (ν=1/20).
The population is (h_* = 1/(1+√19)). The calculation uses the physical
computational receiver and the fully purified complementary bath.
The displayed strict decimal endpoints are checked by 256-bit outward
Arb arithmetic.

The script also checks every point of the closed band
`|h-h*| <= 1/200`. It partitions the exact offsets into 1,000 adjacent
closed intervals of width `1/100000`, enclosing the endpoints and testing
each interval by directed arithmetic. This proves `chi < 3/20` and
`I > 9/50` across the band, with `R=4/25` and `gamma=7/40` strictly
between them. These checks cover the entropy comparisons. The proof in
the paper establishes the coding and metrology conclusions.

## Fixed-mean phase information

From this directory, run the two fixed-mean checks with the same pinned
python-flint dependency.

    python -I -B verify_fixed_mean.py

[EXPECTED-FIXED-MEAN.txt](EXPECTED-FIXED-MEAN.txt) records 256-bit outward
Arb enclosures at total relaxation `p=4681/10240`, bath excited fraction
`ν=1/20` and ground occupations `h=19/100` and `h=18819416449/10^11`.
The replay certifies a strictly positive direct window at each occupation
and evaluates the fixed-mean local phase Fisher information per fully
exposed qubit. It also reports the unrestricted assisted ceiling, the
fraction of that ceiling and the difference from it. The rate at the
second occupation exceeds 99.998% of the assisted ceiling. The paper
establishes attainability at these means.

## Retained checks

From this directory, run the two standard-library checks with CPython.

```sh
python -I verify.py
python -I verify_bounds.py
```

[EXPECTED-MEMORY.txt](EXPECTED-MEMORY.txt) gives the exact dual-rail matrix-unit,
flag probability and wire-count checks. [EXPECTED-BOUNDS.txt](EXPECTED-BOUNDS.txt)
gives the numerical evaluation of the Holevo-entropy bound and its cold
coefficient for three fixed relaxation probabilities. Those values use
floating-point arithmetic. The bundled expected text records the tested
platform’s rounding. The samples illustrate convergence of the two bounds.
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

From the checks directory, run `python -I ../source/window-figure.py` with Matplotlib 3.11.2 to regenerate the two-panel figure at `../source/window-figure.pdf`. The checks and plot can run offline after installing their dependencies.

The fixed-mean replay also checks the negative direct window at the population maximizing the assisted rate for the same channel.
