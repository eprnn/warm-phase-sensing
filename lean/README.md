# Lean supplement for warm phase sensing

The project pins Lean 4.24.0 and Mathlib commit
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From this directory,
with Elan and Python 3.11 or newer installed, run

```sh
lake update
lake exe cache get
lake build
./check.sh
```

The cache command is optional and saves recompiling Mathlib. The strict check
re-elaborates each source with trust level zero and warnings treated as
errors, and prints its SHA-256 and the axiom dependencies of the audited
theorems. `CHECKED.txt` records a replay of the supplied sources.

## Formalized results

- **OneSiteSLD.lean** proves the symmetric logarithmic derivative and
  information identities for the explicit complementary bath state, together
  with the reciprocal-information subtraction and the minimizing population
  denominator.
- **BumpRisk.lean** is an independent auxiliary result. It derives the integrated count-risk bound from a
  conditional variance bound and the exact binomial covariance
  decomposition. It checks the unit mass and finite penalty of a quartic
  bump and the eventual lower bound for each fixed bump.
- **CoveringRisk.lean** proves stability of finite-dimensional optimized
  count risk under average Jordan distance. The QFI corollary takes the
  identity relating QFI to optimized risk as an explicit premise.
- **AssistedBiasEntropy.lean** proves the complementary spectral entropy
  limit for the optimizing ground prior and the conditional scalar
  charged-rate bounds for fixed `0 < p < 1/2`. The latter take the
  assisted ceiling, charged achievability inequality and limiting
  storage rate as inputs.
- **BathSpectrum.lean** factors the characteristic polynomial of the
  explicit complementary bath matrix, verifies the eigenvalues with
  multiplicity, and proves the first-order entropy limit directly for
  the resulting eigenvalue sum with the exact optimizing prior.
- **Attain.lean** proves the existence of a Hermitian environment gauge
  under the receiver SLD equation. This covers rectangular purification
  matrices and allows kernels. The result supplies the attainment step
  in the physical risk argument.
- **ListRisk.lean** proves that the quadratic purification residual equals
  the labelled complementary loss and that their sets of Hermitian
  estimator values coincide. The proof allows coincident physical words,
  zero amplitude weights, and rank-deficient conditional states.
- **ListRiskQFI.lean** proves that the operational Fisher information of a
  finite labelled phase orbit is four times its attained least complementary
  loss. The canonical phase-orbit result checks its derivative, positivity
  and purification directly. A physical application instantiates the
  amplitudes with normalized probe coefficients and the matrices with the
  actual Stinespring coefficients.
- **FiniteFisher.lean** supplies the operational finite-measurement
  supremum, SLD information equality, and purification norm comparison.
  Its imports resolve to the five SLD modules under `MetrologyCore/`;
  the adapter also imports `ListRisk.lean` and `Attain.lean`.

The five `MetrologyCore/` sources are reused from the author's Lean
formalization for [*Parallel phase sensing without noiseless ancillas
under amplitude damping*](https://github.com/eprnn/parallel-phase-sensing).
This package includes complete copies of the files it uses, identified by
SHA-256 in `CHECKED.txt`. The external repository is a reference for the
related work; building this project uses the included sources.

The manuscript supplies the identification with the specific counted-wire
channel, the channel-extension converse, the block-cover construction,
and the realizability and counting of the phase-blind storage channel in
prose.
