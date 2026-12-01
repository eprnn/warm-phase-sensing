import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The kernel-to-kernel block of a two-sided positive-semidefinite tangent vanishes. -/

namespace KernelTangent

open Filter Matrix
open scoped BigOperators Topology ComplexOrder

variable {n : Type*} [Fintype n]

private theorem quadratic_hasDerivAt (ρ : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ)
    (θ : ℝ) (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (x : n → ℂ) :
    HasDerivAt (fun t => star x ⬝ᵥ (ρ t *ᵥ x)) (star x ⬝ᵥ (D *ᵥ x)) θ := by
  simp only [dotProduct, mulVec]
  exact HasDerivAt.fun_sum fun i _ =>
    (HasDerivAt.fun_sum fun j _ => (hD i j).mul_const (x j)).const_mul (star x i)

/-- The quadratic form of the tangent vanishes along every kernel vector.
The positive-semidefinite assumption holds on a two-sided neighborhood. -/
theorem quadratic_eq_zero (ρ : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ)
    (θ : ℝ) (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hρ : ∀ᶠ t in 𝓝 θ, (ρ t).PosSemidef)
    (x : n → ℂ) (hx : ρ θ *ᵥ x = 0) :
    star x ⬝ᵥ (D *ᵥ x) = 0 := by
  have h := quadratic_hasDerivAt ρ D θ hD x
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h
  have hmin : IsLocalMin (fun t => (star x ⬝ᵥ (ρ t *ᵥ x)).re) θ := by
    filter_upwards [hρ] with t ht
    simpa [hx] using ht.re_dotProduct_nonneg x
  have him0 : (fun t => (star x ⬝ᵥ (ρ t *ᵥ x)).im) =ᶠ[𝓝 θ] fun _ => 0 := by
    filter_upwards [hρ] with t ht
    exact (RCLike.nonneg_iff.mp (ht.2 x)).2
  apply Complex.ext
  · exact hmin.hasDerivAt_eq_zero hre
  · exact him.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq him0)

/-- Both arguments may be arbitrary kernel vectors, in any finite basis. -/
theorem cross_eq_zero (ρ : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ)
    (θ : ℝ) (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hρ : ∀ᶠ t in 𝓝 θ, (ρ t).PosSemidef)
    (x y : n → ℂ) (hx : ρ θ *ᵥ x = 0) (hy : ρ θ *ᵥ y = 0) :
    star x ⬝ᵥ (D *ᵥ y) = 0 := by
  have hform := quadratic_eq_zero ρ D θ hD hρ
  have hsum : ρ θ *ᵥ (x + y) = 0 := by simp [mulVec_add, hx, hy]
  have him : ρ θ *ᵥ (x + Complex.I • y) = 0 := by
    simp [mulVec_add, mulVec_smul, hx, hy]
  have h₁ := hform _ hsum
  have h₂ := hform _ him
  simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, hform x hx,
    hform y hy, zero_add, add_zero] at h₁
  simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, hform x hx, hform y hy, zero_add, mul_zero, add_zero,
    smul_eq_mul, Complex.star_def, Complex.conj_I] at h₂
  rw [add_comm, neg_mul, ← sub_eq_add_neg, ← mul_sub] at h₂
  have hdiff := (mul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero
  have heq : star x ⬝ᵥ (D *ᵥ y) = star y ⬝ᵥ (D *ᵥ x) := sub_eq_zero.mp hdiff
  linear_combination (h₁ + heq) / 2

/-- A two-sided tangent of a positive-semidefinite matrix curve is Hermitian. -/
theorem tangent_isHermitian (ρ : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ)
    (θ : ℝ) (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hρ : ∀ᶠ t in 𝓝 θ, (ρ t).PosSemidef) :
    D.IsHermitian := by
  ext i j
  rw [conjTranspose_apply]
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hD j i)
  have heq : (fun t => ρ t i j) =ᶠ[𝓝 θ] fun t => star (ρ t j i) := by
    filter_upwards [hρ] with t ht
    exact (congrArg (fun M : Matrix n n ℂ => M i j) ht.isHermitian).symm
  exact (h.congr_of_eventuallyEq heq).unique (hD i j)

/-- In an eigenbasis at the operating point, a zero eigenvalue sum implies
that the corresponding tangent entry vanishes. The eigenvalues are real,
and their nonnegativity follows from the positive-semidefinite curve. -/
theorem entry_eq_zero_of_eigenvalue_sum [DecidableEq n]
    (ρ : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ)
    (θ : ℝ) (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hρ : ∀ᶠ t in 𝓝 θ, (ρ t).PosSemidef)
    (eigenvalues : n → ℝ)
    (hdiag : ρ θ = diagonal fun i => (eigenvalues i : ℂ))
    (i j : n) (hsum : eigenvalues i + eigenvalues j = 0) :
    D i j = 0 := by
  have hpos : (diagonal fun i => (eigenvalues i : ℂ)).PosSemidef :=
    hdiag ▸ hρ.self_of_nhds
  have hnonneg (k : n) : 0 ≤ eigenvalues k :=
    (RCLike.nonneg_iff.mp (posSemidef_diagonal_iff.mp hpos k)).1
  have hi : eigenvalues i = 0 := by linarith [hnonneg i, hnonneg j]
  have hj : eigenvalues j = 0 := by linarith [hnonneg i, hnonneg j]
  have hkernel (k : n) (hk : eigenvalues k = 0) :
      ρ θ *ᵥ Pi.single k (1 : ℂ) = 0 := by
    simp [hdiag, hk]
  have h := cross_eq_zero ρ D θ hD hρ _ _ (hkernel i hi) (hkernel j hj)
  have hstar : star (Pi.single i (1 : ℂ) : n → ℂ) = Pi.single i (1 : ℂ) := by
    rw [← Pi.single_star, star_one]
  simpa [hstar, mulVec_single_one, single_dotProduct, col] using h

end KernelTangent

#print axioms KernelTangent.quadratic_eq_zero
#print axioms KernelTangent.cross_eq_zero
#print axioms KernelTangent.tangent_isHermitian
#print axioms KernelTangent.entry_eq_zero_of_eigenvalue_sum
