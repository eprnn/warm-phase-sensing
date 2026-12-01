import Mathlib
import MetrologyCore.FlaggedSLD
import MetrologyCore.KernelTangent

namespace SLDExistence
open Matrix Filter
open scoped Matrix Topology BigOperators ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem conjugated_derivative (ρ : ℝ → Matrix n n ℂ) (D U V : Matrix n n ℂ)
    (θ : ℝ) (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (i j : n) :
    HasDerivAt (fun t => (U * ρ t * V) i j) ((U * D * V) i j) θ := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ =>
    (HasDerivAt.fun_sum fun l _ => (hD l k).const_mul (U i l)).mul_const (V k j)

/-- Every two-sided entrywise differentiable PSD curve admits a Hermitian
SLD at the operating point. There is no full-rank or constant-rank hypothesis. -/
theorem exists_isSLD (ρ : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ)
    (θ : ℝ) (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hρ : ∀ᶠ t in 𝓝 θ, (ρ t).PosSemidef) :
    ∃ L, FlaggedSLD.IsSLD (ρ θ) D L := by
  let H := hρ.self_of_nhds.isHermitian
  let U : Matrix n n ℂ := H.eigenvectorUnitary
  have hr : U * Uᴴ = 1 := unitary.coe_mul_star_self H.eigenvectorUnitary
  have hr' (X : Matrix n n ℂ) : U * (Uᴴ * X) = X := by rw [← Matrix.mul_assoc, hr, one_mul]
  let σ := fun t => Uᴴ * ρ t * U
  let B := Uᴴ * D * U
  have hB := conjugated_derivative ρ D Uᴴ U θ hD
  have hσ : ∀ᶠ t in 𝓝 θ, (σ t).PosSemidef :=
    hρ.mono fun t ht => ht.conjTranspose_mul_mul_same U
  have hdiag : σ θ = diagonal (fun i => (H.eigenvalues i : ℂ)) :=
    H.star_mul_self_mul_eq_diagonal
  let A := FlaggedSLD.spectralSLD H.eigenvalues B
  have hA : FlaggedSLD.IsSLD (σ θ) B A := by
    rw [hdiag]
    exact FlaggedSLD.spectralSLD_isSLD _ _ (KernelTangent.tangent_isHermitian σ B θ hB hσ)
      (KernelTangent.entry_eq_zero_of_eigenvalue_sum σ B θ hB hσ _ hdiag)
  refine ⟨U * A * Uᴴ, ?_, ?_⟩
  · simpa only [conjTranspose_conjTranspose] using
      isHermitian_conjTranspose_mul_mul Uᴴ hA.1
  · have eq := congrArg (fun X : Matrix n n ℂ => U * X * Uᴴ) hA.2
    change U * (A * (Uᴴ * ρ θ * U) + (Uᴴ * ρ θ * U) * A) * Uᴴ =
      U * ((2 : ℂ) • (Uᴴ * D * U)) * Uᴴ at eq
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hr, hr', mul_one] using eq

end SLDExistence
