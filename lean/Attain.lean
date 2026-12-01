import Mathlib

namespace WarmComplementary
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder
set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem innerInverse {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    ∃ T : Matrix ι ι ℂ, P * T * P = P := by
  let U : Matrix ι ι ℂ := hP.eigenvectorUnitary
  let d : ι → ℂ := fun i => (hP.eigenvalues i : ℂ)
  let D := diagonal d
  let E := diagonal (fun i => (d i)⁻¹)
  have spec : P = U * D * Uᴴ := hP.spectral_theorem
  have inv : Uᴴ * U = 1 := unitary.coe_star_mul_self hP.eigenvectorUnitary
  have cancel (B : Matrix ι ι ℂ) : Uᴴ * (U * B) = B := by rw [← Matrix.mul_assoc, inv, one_mul]
  have ded : D * E * D = D := by
    dsimp [D,E]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    simp
  refine ⟨U * E * Uᴴ, ?_⟩
  rw [spec]
  have ded' (B : Matrix ι ι ℂ) : D * (E * (D * B)) = D * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ded]
  simp only [Matrix.mul_assoc, cancel, ded']

/-- If Aρ is Hermitian for ρ=WW†, AW is implementable by a Hermitian
right action on the purification, including singular reduced states. -/
theorem exists_right_hermitian (W : Matrix ι κ ℂ) (A : Matrix ι ι ℂ)
    (hA : (A * (W * Wᴴ)).IsHermitian) :
    ∃ H : Matrix κ κ ℂ, H.IsHermitian ∧ W * H = A * W := by
  let P := W * Wᴴ
  have hp : P.IsHermitian := isHermitian_mul_conjTranspose_self W
  obtain ⟨T, ht⟩ := innerInverse hp
  have ht' : P * Tᴴ * P = P := by
    have e := congrArg Matrix.conjTranspose ht
    simpa only [Matrix.conjTranspose_mul, hp.eq, Matrix.mul_assoc] using e
  have undo : P * T * W = W := by
    have z : (P * T - 1) * (W * Wᴴ) = 0 := by
      change (P * T - 1) * P = 0
      rw [Matrix.sub_mul, ht, one_mul, sub_self]
    have e := (mul_self_mul_conjTranspose_eq_zero W (P * T - 1)).mp z
    simpa only [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] using e
  have comm : P * Aᴴ = A * P := by
    change (A * P).IsHermitian at hA
    simpa only [Matrix.conjTranspose_mul, hp.eq] using hA.eq
  refine ⟨(T * W)ᴴ * (A * P) * (T * W), isHermitian_conjTranspose_mul_mul _ hA, ?_⟩
  calc W * ((T * W)ᴴ * (A * P) * (T * W))
      = (P * Tᴴ * (A * P)) * (T * W) := by
        simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (P * Tᴴ * P * Aᴴ) * (T * W) := by rw [← comm]; simp only [Matrix.mul_assoc]
    _ = A * W := by rw [ht', comm, Matrix.mul_assoc, ← Matrix.mul_assoc P, undo]

/-- Finite-dimensional purification attainment for the phase orbit of WW†.
The only equation assumed of L is the actual SLD Sylvester equation. -/
theorem exists_purification_gauge (W : Matrix ι κ ℂ) (G L : Matrix ι ι ℂ)
    (hG : G.IsHermitian) (hL : L.IsHermitian)
    (hs : L * (W * Wᴴ) + (W * Wᴴ) * L =
      (2 : ℂ) • (Complex.I • (G * (W * Wᴴ) - (W * Wᴴ) * G))) :
    ∃ H : Matrix κ κ ℂ, H.IsHermitian ∧
      Complex.I • (G * W) - Complex.I • (W * H) = (1/2 : ℂ) • (L * W) := by
  let P := W * Wᴴ
  have hp : P.IsHermitian := isHermitian_mul_conjTranspose_self W
  let k := Complex.I / 2
  have kk : k * ((2 : ℂ) * Complex.I) = -1 := by
    dsimp [k]; ring_nf; simp
  have ks : star k = -k := by simp [k, neg_div]
  have eq := congrArg (fun M : Matrix ι ι ℂ => k • M) hs
  change k • (L * P + P * L) = k • ((2 : ℂ) • (Complex.I • (G * P - P * G))) at eq
  rw [smul_smul (2 : ℂ), smul_smul, kk, neg_one_smul, smul_add] at eq
  have ha : ((G + k • L) * P).IsHermitian := by
    change ((G + k • L) * P)ᴴ = (G + k • L) * P
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hG.eq, hL.eq, hp.eq, ks, Matrix.add_mul, Matrix.smul_mul,
      neg_smul]
    calc _ = G * P + (-(G * P - P * G)) - k • (P * L) := by abel
         _ = _ := by rw [← eq]; abel
  obtain ⟨H,hH,hw⟩ := exists_right_hermitian W (G + k • L) ha
  refine ⟨H,hH,?_⟩
  have ik : Complex.I * k = -(1/2 : ℂ) := by
    dsimp [k]; ring_nf; simp [div_eq_mul_inv]
  rw [hw, Matrix.add_mul, Matrix.smul_mul, smul_add, smul_smul, ik, neg_smul]
  abel

#print axioms exists_purification_gauge
end WarmComplementary
