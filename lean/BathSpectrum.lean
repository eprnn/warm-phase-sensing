import OneSiteSLD
import AssistedBiasEntropy

open Matrix Polynomial

namespace WarmBathSpectrum

noncomputable def upWeight (p ν h : ℝ) : ℝ := h * (p * ν)
noncomputable def downWeight (p ν h : ℝ) : ℝ := (1-h) * (p * (1-ν))
noncomputable def blockTrace (p ν h : ℝ) : ℝ := 1 - upWeight p ν h - downWeight p ν h
noncomputable def blockDet (p ν h : ℝ) : ℝ := h * (1-h) * (p*ν) * (p*(1-ν))
noncomputable def gap (p ν h : ℝ) : ℝ :=
  Real.sqrt (blockTrace p ν h ^ 2 - 4 * blockDet p ν h)
noncomputable def plusWeight (p ν h : ℝ) : ℝ := (blockTrace p ν h + gap p ν h) / 2
noncomputable def minusWeight (p ν h : ℝ) : ℝ := (blockTrace p ν h - gap p ν h) / 2

open WarmOneSite

/-- The characteristic polynomial of the explicit complementary output.
The four real factors give the eigenvalues with multiplicity. -/
theorem bath_charpoly {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : ℝ) :
    (bathState p ν h).charpoly =
      (X - C (plusWeight p ν h : ℂ)) * (X - C (minusWeight p ν h : ℂ)) *
      ((X - C (upWeight p ν h : ℂ)) * (X - C (downWeight p ν h : ℂ))) := by
  have hd : (noJumpState p ν h).det = (blockDet p ν h : ℂ) := by
    refine Complex.ext ?_ ?_
    · rw [Complex.ofReal_re, noJump_determinant hp hν₀ hν₁]
      unfold blockDet
      ring
    · rw [noJumpState_eq hp hν₀ hν₁, det_fin_two]
      change ((a p ν h : ℂ) * (b p ν h : ℂ) -
        (crossAmplitude p ν : ℂ) * (crossAmplitude p ν : ℂ)).im = _
      simp [Complex.mul_im]
  have ht : (noJumpState p ν h).trace = (blockTrace p ν h : ℂ) := by
    rw [noJumpState_eq hp hν₀ hν₁, Matrix.trace, Fin.sum_univ_two]
    change (a p ν h : ℂ) + (b p ν h : ℂ) = _
    push_cast [a, b, blockTrace, upWeight, downWeight]
    ring
  have hcross : crossAmplitude p ν * crossAmplitude p ν ≥ 0 := by
    nlinarith [sq_nonneg (crossAmplitude p ν)]
  have hrealDet : a p ν h * b p ν h - crossAmplitude p ν * crossAmplitude p ν =
      blockDet p ν h := by
    rw [noJumpState_eq hp hν₀ hν₁, det_fin_two] at hd
    change (a p ν h : ℂ) * (b p ν h : ℂ) -
      (crossAmplitude p ν : ℂ) * (crossAmplitude p ν : ℂ) = _ at hd
    exact_mod_cast hd
  have hrealTrace : a p ν h + b p ν h = blockTrace p ν h := by
    unfold a b blockTrace upWeight downWeight
    ring
  have hdisc : 0 ≤ blockTrace p ν h ^ 2 - 4 * blockDet p ν h := by
    rw [← hrealTrace, ← hrealDet]
    nlinarith [sq_nonneg (a p ν h - b p ν h)]
  have hg : gap p ν h ^ 2 = blockTrace p ν h ^ 2 - 4 * blockDet p ν h :=
    Real.sq_sqrt hdisc
  have hsum : plusWeight p ν h + minusWeight p ν h = blockTrace p ν h := by
    unfold plusWeight minusWeight
    ring
  have hprod : plusWeight p ν h * minusWeight p ν h = blockDet p ν h := by
    unfold plusWeight minusWeight
    nlinarith only [hg]
  have hpoly : (noJumpState p ν h).charpoly =
      (X - C (plusWeight p ν h : ℂ)) * (X - C (minusWeight p ν h : ℂ)) := by
    rw [Matrix.charpoly_fin_two, ht, hd, ← hsum, ← hprod]
    push_cast
    simp only [map_add, map_mul]
    ring
  rw [bathState, Matrix.charpoly_fromBlocks_zero₁₂, hpoly, jumpState,
    Matrix.charpoly_diagonal, Fin.prod_univ_two]
  rfl

/-- Root multiplicities are retained, including coincident weights. -/
theorem bath_eigenvalues {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : ℝ) :
    (bathState p ν h).charpoly.roots =
      ({(upWeight p ν h : ℂ), (downWeight p ν h : ℂ),
        (plusWeight p ν h : ℂ), (minusWeight p ν h : ℂ)} : Multiset ℂ) := by
  let weights : Multiset ℂ := {(upWeight p ν h : ℂ), (downWeight p ν h : ℂ),
    (plusWeight p ν h : ℂ), (minusWeight p ν h : ℂ)}
  change _ = weights
  convert Polynomial.roots_multiset_prod_X_sub_C weights using 2
  rw [bath_charpoly hp hν₀ hν₁]
  simp [weights, mul_assoc, mul_comm, mul_left_comm]

/-- The scalar expression in the limit module uses exactly the four
weights in the characteristic polynomial and the two binary letter entropies. -/
theorem entropy_expression (p ν h : ℝ) :
    AssistedBiasEntropy.spectralHolevo p ν h =
    (Real.negMulLog (upWeight p ν h) + Real.negMulLog (downWeight p ν h) +
      Real.negMulLog (plusWeight p ν h) + Real.negMulLog (minusWeight p ν h) -
      (h * Real.binEntropy (p * ν) + (1 - h) * Real.binEntropy (p * (1 - ν)))) /
      Real.log 2 := rfl

/-- The entropy difference evaluated on the eigenvalues with multiplicity
of the explicit complementary output and the two binary letter spectra. -/
noncomputable def bathHolevo (p ν h : ℝ) : ℝ :=
  (((bathState p ν h).charpoly.roots.map (fun x => Real.negMulLog x.re)).sum -
    (h * Real.binEntropy (p * ν) + (1 - h) * Real.binEntropy (p * (1 - ν)))) /
    Real.log 2

theorem bathHolevo_eq {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : ℝ) : bathHolevo p ν h = AssistedBiasEntropy.spectralHolevo p ν h := by
  rw [bathHolevo, bath_eigenvalues hp hν₀ hν₁, entropy_expression]
  simp [add_assoc]

open Filter Set Topology

theorem physical_prior_entropy_first_order (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2) :
    Tendsto (fun ν => bathHolevo p ν
      (Real.sqrt ν / (Real.sqrt ν + Real.sqrt (1 - ν))) / Real.sqrt ν)
      AssistedBiasEntropy.cold (𝓝 (Real.logb 2 (1 / (1 - p)))) := by
  have ht : Tendsto (fun ν : ℝ => ν) AssistedBiasEntropy.cold (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine (AssistedBiasEntropy.assisted_prior_entropy_first_order p hp hhalf).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    ht.eventually_lt_const zero_lt_one] with ν hν₀ hν₁
  rw [bathHolevo_eq (hhalf.trans (by norm_num)) hν₀ hν₁]

end WarmBathSpectrum

#print axioms WarmBathSpectrum.bath_charpoly
#print axioms WarmBathSpectrum.entropy_expression

#print axioms WarmBathSpectrum.bath_eigenvalues
#print axioms WarmBathSpectrum.physical_prior_entropy_first_order
