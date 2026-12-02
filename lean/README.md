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
- **FiniteListRisk.lean** proves `purificationRisk_stability` for two
  finite amplitude lists with a common count law. Each count fiber's
  weighted bath matrix must equal the corresponding count probability
  times the supplied normalized bath density. The bound is the squared
  count range times the common count-weighted Jordan distance. The list
  index sets may differ. The same file proves `bathRisk_le_symmetrized`
  for a weighted permutation average. The weights are nonnegative, the
  permutation weights sum to one, each bath matrix is positive semidefinite,
  and the given permutations preserve counts and transport the bath
  matrices by basis reindexing. The same module's
  `information_lower_of_residual_control` derives the factor-four
  finite receiver estimate with square-root argument `2*e-e^2`.
  It takes the two information-to-residual identities, the uniform
  residual comparison with a common bounded-effect distance, and the
  overlap and distance inequalities as explicit hypotheses.
- **ColdWindow.lean** proves `positive_window_of_entropy_bound` for the
  explicit population under the concrete entropy-of-mixing inequality.
  It proves `paper_relative_loss_limit` from the exact zero-bath rate and
  the assisted identity for sufficiently small positive bath populations.
  These are scalar results.

The fixed-population section adds the following finite calculations.

- **FixedPopulationGauge.lean** proves that the weighted two-vector quadratic problem has a least value. It constructs the corresponding real symmetric no-jump block and jump gauges for the thermal channel and proves that these attain the minimum among such blocks.
- **FlaggedPopulation.lean** uses an explicit flag encoding and partial trace. It checks logical coherence cancellation in the sensor marginal, exact recentering of the finite preparation, unitarity of the terminal rotation, its coherence and tangent traces, and the leading coefficient quotient at its specified slope.
- **OccupationTransfer.lean** proves that preserving excitation-shell weights preserves the total occupation of a pure word superposition. Its exact-mean correction counts the additional pure probes, including a possible fractionally occupied qubit.

- **ThermalGaugeReduction.lean** proves that projecting any feasible complex Hermitian bath gauge onto a real charge-preserving block retains the full operator constraint and can only reduce the weighted residual for the explicit thermal Stinespring columns.
- **ThermalGaugeMinimum.lean** combines that projection with the attained real-block minimum for the original complex four-dimensional problem. It also proves the corresponding Fisher coefficient after multiplying by four. Its operator statement uses the matrices $R=VG-(I\otimes H)V$, $V^\dagger R$ and $\operatorname{Re}\operatorname{Tr}(C^\dagger R^\dagger R C)$. The minimum is attained for every interior $p,\nu,h$.

The five `MetrologyCore/` sources are reused from the author's Lean
formalization for [*Parallel phase sensing without noiseless ancillas
under amplitude damping*](https://github.com/eprnn/parallel-phase-sensing).
This package includes complete copies of the files it uses, identified by
SHA-256 in `CHECKED.txt`. The external repository is a reference for the
related work. Building this project uses the included sources.

The manuscript supplies the physical interpretation of the matrix
and permutation hypotheses, the many-use converse, and the coding
and coherent receiver arguments in prose, including the construction
of the physical lists and the limiting channel rate.
