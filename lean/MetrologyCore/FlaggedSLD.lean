import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The SLD and trace-square identities for finite orthogonal direct sums. -/

namespace FlaggedSLD

open Matrix
open scoped BigOperators

/-- The symmetric logarithmic derivative equation at a state and its tangent.
It is written with both sides multiplied by two. -/
def IsSLD {n : Type*} [Fintype n] (ρ D L : Matrix n n ℂ) : Prop :=
  L.IsHermitian ∧ L * ρ + ρ * L = (2 : ℂ) • D

/-- The real trace-square expression for the quantum Fisher information. -/
noncomputable def information {n : Type*} [Fintype n] [DecidableEq n] (ρ L : Matrix n n ℂ) : ℝ :=
  (trace (ρ * L ^ 2)).re

section Choice

variable {n : Type*} [Fintype n]

private theorem trace_pairing (ρ A B : Matrix n n ℂ) :
    trace ((A * ρ + ρ * A) * B) = trace (A * (ρ * B + B * ρ)) := by
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, Matrix.mul_assoc,
    Matrix.mul_assoc, trace_mul_comm ρ, ← Matrix.mul_assoc A B ρ]

variable [DecidableEq n]

private theorem trace_square_eq (ρ D A : Matrix n n ℂ) (hA : IsSLD ρ D A) :
    trace (ρ * A ^ 2) = trace (D * A) := by
  have heq := congrArg (fun M => trace (M * A)) hA.2
  change trace ((A * ρ + ρ * A) * A) = trace (((2 : ℂ) • D) * A) at heq
  rw [Matrix.add_mul, trace_add, trace_mul_cycle A ρ A, trace_mul_comm (A * A) ρ,
    Matrix.mul_assoc ρ A A, ← pow_two, ← two_mul, Matrix.smul_mul, trace_smul, smul_eq_mul] at heq
  exact mul_left_cancel₀ two_ne_zero heq

/-- The trace-square information is independent of the chosen Hermitian
solution, even for a singular state. -/
theorem information_eq_of_isSLD (ρ D A B : Matrix n n ℂ)
    (hA : IsSLD ρ D A) (hB : IsSLD ρ D B) :
    information ρ A = information ρ B := by
  have heq := trace_pairing ρ A B
  rw [hA.2, add_comm (ρ * B) (B * ρ), hB.2, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, trace_mul_comm A D] at heq
  have h := mul_left_cancel₀ two_ne_zero heq
  unfold information
  rw [trace_square_eq ρ D A hA, trace_square_eq ρ D B hB, h]

end Choice

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The paper's entrywise spectral-basis formula for the SLD. -/
noncomputable def spectralSLD (eigenvalues : n → ℝ) (D : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => if eigenvalues i + eigenvalues j = 0 then 0 else
    2 * D i j / ((eigenvalues i + eigenvalues j : ℝ) : ℂ)

/-- The formula solves the SLD equation in a diagonal basis, provided the
derivative vanishes wherever the eigenvalue sum vanishes. -/
theorem spectralSLD_isSLD (eigenvalues : n → ℝ) (D : Matrix n n ℂ) (hD : D.IsHermitian)
    (hs : ∀ i j, eigenvalues i + eigenvalues j = 0 → D i j = 0) :
    IsSLD (diagonal fun i => (eigenvalues i : ℂ)) D (spectralSLD eigenvalues D) := by
  constructor
  · have hentry (i j : n) : star (D j i) = D i j :=
      congrArg (fun M : Matrix n n ℂ => M i j) hD
    ext i j
    rw [conjTranspose_apply]
    by_cases h : eigenvalues i + eigenvalues j = 0
    · simp [spectralSLD, h, add_comm (eigenvalues j) (eigenvalues i)]
    · simp [spectralSLD, h, add_comm (eigenvalues j) (eigenvalues i), hentry]
  · ext i j
    rw [add_apply, mul_diagonal, diagonal_mul, smul_apply, smul_eq_mul,
      mul_comm (↑(eigenvalues i) : ℂ), ← mul_add, add_comm (↑(eigenvalues j) : ℂ),
      ← Complex.ofReal_add]
    by_cases h : eigenvalues i + eigenvalues j = 0
    · simp [h, hs i j h]
    · have h' : ((eigenvalues i + eigenvalues j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
      rw [spectralSLD, if_neg h, div_mul_cancel₀ _ h']

end Spectral

section DirectSum

variable {F : Type*} [DecidableEq F]
variable {n : F → Type*}

/-- Orthogonal direct sum with real weights. -/
def weighted (q : F → ℝ) (A : ∀ f, Matrix (n f) (n f) ℂ) :
    Matrix (Σ f, n f) (Σ f, n f) ℂ :=
  blockDiagonal' fun f => (q f : ℂ) • A f

/-- At a real operating point, constant weights multiply the component
derivatives entrywise, with zero derivatives between distinct sectors. -/
theorem weighted_hasDerivAt (q : F → ℝ)
    (ρ : ℝ → ∀ f, Matrix (n f) (n f) ℂ)
    (θ : ℝ) (D : ∀ f, Matrix (n f) (n f) ℂ)
    (hD : ∀ f i j, HasDerivAt (fun t => ρ t f i j) (D f i j) θ)
    (i j : Σ f, n f) :
    HasDerivAt (fun t => weighted q (ρ t) i j) (weighted q D i j) θ := by
  rcases i with ⟨f, i⟩
  rcases j with ⟨g, j⟩
  by_cases h : f = g
  · subst g
    simpa only [weighted, blockDiagonal'_apply_eq, smul_apply, smul_eq_mul,
      Complex.real_smul] using (hD f i j).fun_const_smul (q f)
  · simpa only [weighted, blockDiagonal'_apply_ne _ _ _ h] using
      (hasDerivAt_const θ (0 : ℂ))

variable [Fintype F] [∀ f, Fintype (n f)]

/-- The direct sum of the block SLDs solves the SLD equation for a direct sum
whose state and tangent have the same weights. -/
theorem directSum_isSLD (q : F → ℝ) (ρ D L : ∀ f, Matrix (n f) (n f) ℂ)
    (hL : ∀ f, IsSLD (ρ f) (D f) (L f)) :
    IsSLD (weighted q ρ) (weighted q D) (blockDiagonal' L) := by
  constructor
  · rw [IsHermitian, blockDiagonal'_conjTranspose]
    congr 1
    funext f
    exact (hL f).1
  · unfold weighted
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_add,
      ← blockDiagonal'_smul]
    congr 1
    funext f
    change L f * ((q f : ℂ) • ρ f) + ((q f : ℂ) • ρ f) * L f =
      (2 : ℂ) • ((q f : ℂ) • D f)
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, (hL f).2, smul_comm]

variable [∀ f, DecidableEq (n f)]

/-- The trace-square information for the block-diagonal SLD is the weighted
sum of the block trace-square informations. -/
theorem directSum_information (q : F → ℝ) (ρ L : ∀ f, Matrix (n f) (n f) ℂ) :
    information (weighted q ρ) (blockDiagonal' L) =
      ∑ f, q f * information (ρ f) (L f) := by
  simp only [information, weighted, ← blockDiagonal'_pow, ← blockDiagonal'_mul,
    trace_blockDiagonal', Matrix.smul_mul, Matrix.trace_smul, Complex.re_sum,
    Pi.pow_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

/-- Eq. (4), equality. Finite flag sectors may have different dimensions. -/
theorem flaggedSLD (q : F → ℝ) (ρ D L : ∀ f, Matrix (n f) (n f) ℂ)
    (hL : ∀ f, IsSLD (ρ f) (D f) (L f)) :
    IsSLD (weighted q ρ) (weighted q D) (blockDiagonal' L) ∧
    information (weighted q ρ) (blockDiagonal' L) =
      ∑ f, q f * information (ρ f) (L f) :=
  ⟨directSum_isSLD q ρ D L hL, directSum_information q ρ L⟩

/-- The weighted information equality holds for every SLD of the full
state and tangent, even if the chosen SLD is not written in block form. -/
theorem flaggedInformation_of_isSLD (q : F → ℝ)
    (ρ D L : ∀ f, Matrix (n f) (n f) ℂ)
    (S : Matrix (Σ f, n f) (Σ f, n f) ℂ)
    (hL : ∀ f, IsSLD (ρ f) (D f) (L f))
    (hS : IsSLD (weighted q ρ) (weighted q D) S) :
    information (weighted q ρ) S = ∑ f, q f * information (ρ f) (L f) :=
  (information_eq_of_isSLD _ _ _ _ hS (directSum_isSLD q ρ D L hL)).trans
    (directSum_information q ρ L)

end DirectSum

#print axioms flaggedSLD
#print axioms flaggedInformation_of_isSLD
#print axioms information_eq_of_isSLD
#print axioms weighted_hasDerivAt
#print axioms spectralSLD_isSLD

end FlaggedSLD
